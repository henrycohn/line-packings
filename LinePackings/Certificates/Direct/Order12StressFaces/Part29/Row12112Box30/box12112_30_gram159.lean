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
private theorem box12112_30_gram159_run : box12112_30_gram121_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram121_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram121_right

private def box12112_30_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram121_right 0 0 2 3 (41831480650853) false).map Grid.toRows)
private def box12112_30_gram159_left : Option (Grid 12) := box12112_30_gram159_leftRows.map Grid.ofRows
private theorem box12112_30_gram159_left_eq : splitChild? row12112Orientation.signs box12112_30_gram121_right 0 0 2 3 (41831480650853) false = box12112_30_gram159_left := by decide +kernel

private def box12112_30_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram121_right 0 0 2 3 (41831480650853) true).map Grid.toRows)
private def box12112_30_gram159_right : Option (Grid 12) := box12112_30_gram159_rightRows.map Grid.ofRows
private theorem box12112_30_gram159_right_eq : splitChild? row12112Orientation.signs box12112_30_gram121_right 0 0 2 3 (41831480650853) true = box12112_30_gram159_right := by decide +kernel

private def box12112_30_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram159_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130))).map Grid.toRows)
private def box12112_30_gram160_run0 : Option (Grid 12) := box12112_30_gram160_run0Rows.map Grid.ofRows
private theorem box12112_30_gram160_run0_eq : (box12112_30_gram159_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130)) = box12112_30_gram160_run0 := by decide +kernel

private theorem box12112_30_gram160_run : box12112_30_gram159_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130) = box12112_30_gram160_run0 :=
  box12112_30_gram160_run0_eq

private def box12112_30_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram160_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram160_left : Option (Grid 12) := box12112_30_gram160_leftRows.map Grid.ofRows
private theorem box12112_30_gram160_left_eq : splitChild? row12112Orientation.signs box12112_30_gram160_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram160_left := by decide +kernel

private def box12112_30_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram160_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram160_right : Option (Grid 12) := box12112_30_gram160_rightRows.map Grid.ofRows
private theorem box12112_30_gram160_right_eq : splitChild? row12112Orientation.signs box12112_30_gram160_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram160_right := by decide +kernel

private def box12112_30_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram160_left.bind (run row12112Orientation.signs 7 0xb263b372b276b165768386326132))).map Grid.toRows)
private def box12112_30_gram161_run0 : Option (Grid 12) := box12112_30_gram161_run0Rows.map Grid.ofRows
private theorem box12112_30_gram161_run0_eq : (box12112_30_gram160_left.bind (run row12112Orientation.signs 7 0xb263b372b276b165768386326132)) = box12112_30_gram161_run0 := by decide +kernel

private theorem box12112_30_gram161_run : box12112_30_gram160_left.bind (run row12112Orientation.signs 7 0xb263b372b276b165768386326132) = box12112_30_gram161_run0 :=
  box12112_30_gram161_run0_eq

private def box12112_30_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram161_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram161_left : Option (Grid 12) := box12112_30_gram161_leftRows.map Grid.ofRows
private theorem box12112_30_gram161_left_eq : splitChild? row12112Orientation.signs box12112_30_gram161_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram161_left := by decide +kernel

private def box12112_30_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram161_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram161_right : Option (Grid 12) := box12112_30_gram161_rightRows.map Grid.ofRows
private theorem box12112_30_gram161_right_eq : splitChild? row12112Orientation.signs box12112_30_gram161_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram161_right := by decide +kernel

private def box12112_30_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram161_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b372b263b372b263b3729283b263b3729365b2639582b37292867283b2635382b3728632))).map Grid.toRows)
private def box12112_30_gram162_run0 : Option (Grid 12) := box12112_30_gram162_run0Rows.map Grid.ofRows
private theorem box12112_30_gram162_run0_eq : (box12112_30_gram161_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b372b263b372b263b3729283b263b3729365b2639582b37292867283b2635382b3728632)) = box12112_30_gram162_run0 := by decide +kernel

private theorem box12112_30_gram162_run : box12112_30_gram161_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b372b263b372b263b3729283b263b3729365b2639582b37292867283b2635382b3728632) = box12112_30_gram162_run0 :=
  box12112_30_gram162_run0_eq

private def box12112_30_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram162_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram162_left : Option (Grid 12) := box12112_30_gram162_leftRows.map Grid.ofRows
private theorem box12112_30_gram162_left_eq : splitChild? row12112Orientation.signs box12112_30_gram162_run0 0 0 2 3 (35853926302227) false = box12112_30_gram162_left := by decide +kernel

private def box12112_30_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram162_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram162_right : Option (Grid 12) := box12112_30_gram162_rightRows.map Grid.ofRows
private theorem box12112_30_gram162_right_eq : splitChild? row12112Orientation.signs box12112_30_gram162_run0 0 0 2 3 (35853926302227) true = box12112_30_gram162_right := by decide +kernel

private def box12112_30_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram162_left.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b13271325132928697837283b26381635382b37293628632813261322130))).map Grid.toRows)
private def box12112_30_gram163_run0 : Option (Grid 12) := box12112_30_gram163_run0Rows.map Grid.ofRows
private theorem box12112_30_gram163_run0_eq : (box12112_30_gram162_left.bind (run row12112Orientation.signs 32 0x5031502151baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b13271325132928697837283b26381635382b37293628632813261322130)) = box12112_30_gram163_run0 := by decide +kernel

private def box12112_30_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram163_run0.bind (run row12112Orientation.signs 1 0x5031))).map Grid.toRows)
private def box12112_30_gram163_run32 : Option (Grid 12) := box12112_30_gram163_run32Rows.map Grid.ofRows
private theorem box12112_30_gram163_run32_eq : (box12112_30_gram163_run0.bind (run row12112Orientation.signs 1 0x5031)) = box12112_30_gram163_run32 := by decide +kernel

private theorem box12112_30_gram163_run : box12112_30_gram162_left.bind (run row12112Orientation.signs 33 0x5031502151baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b13271325132928697837283b26381635382b37293628632813261322130) = box12112_30_gram163_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x5031502151baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b13271325132928697837283b26381635382b37293628632813261322130 box12112_30_gram163_run0_eq (box12112_30_gram163_run32_eq)

def box12112_30_gram163 : Tree 12 := .close 33 0x5031502151baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b13271325132928697837283b26381635382b37293628632813261322130
private theorem box12112_30_gram163_checked : box12112_30_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram162_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram163_run (by decide +kernel)

private def box12112_30_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram162_right.bind (run row12112Orientation.signs 26 0x81949172713284b172b1b8719286b1a5a19497837283b563b26353829182b3729362b8328632b5326532b1328132713251322130))).map Grid.toRows)
private def box12112_30_gram164_run0 : Option (Grid 12) := box12112_30_gram164_run0Rows.map Grid.ofRows
private theorem box12112_30_gram164_run0_eq : (box12112_30_gram162_right.bind (run row12112Orientation.signs 26 0x81949172713284b172b1b8719286b1a5a19497837283b563b26353829182b3729362b8328632b5326532b1328132713251322130)) = box12112_30_gram164_run0 := by decide +kernel

private theorem box12112_30_gram164_run : box12112_30_gram162_right.bind (run row12112Orientation.signs 26 0x81949172713284b172b1b8719286b1a5a19497837283b563b26353829182b3729362b8328632b5326532b1328132713251322130) = box12112_30_gram164_run0 :=
  box12112_30_gram164_run0_eq

def box12112_30_gram164 : Tree 12 := .close 26 0x81949172713284b172b1b8719286b1a5a19497837283b563b26353829182b3729362b8328632b5326532b1328132713251322130
private theorem box12112_30_gram164_checked : box12112_30_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram162_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram164_run (by decide +kernel)

def box12112_30_gram162 : Tree 12 := .split 22 0xb372b263b372b263b372b263b372b263b3729283b263b3729365b2639582b37292867283b2635382b3728632 2 3 (35853926302227) box12112_30_gram163 box12112_30_gram164
private theorem box12112_30_gram162_checked : box12112_30_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram162_run box12112_30_gram162_left_eq box12112_30_gram162_right_eq box12112_30_gram163_checked box12112_30_gram164_checked

private def box12112_30_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram161_right.bind (run row12112Orientation.signs 32 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532b43242514031431054bab263b372b532b432403143104298b2639263b372936240319283b2635163b372936265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_30_gram165_run0 : Option (Grid 12) := box12112_30_gram165_run0Rows.map Grid.ofRows
private theorem box12112_30_gram165_run0_eq : (box12112_30_gram161_right.bind (run row12112Orientation.signs 32 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532b43242514031431054bab263b372b532b432403143104298b2639263b372936240319283b2635163b372936265325132438192867283b2635382b37286328132)) = box12112_30_gram165_run0 := by decide +kernel

private def box12112_30_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram165_run0.bind (run row12112Orientation.signs 18 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532))).map Grid.toRows)
private def box12112_30_gram165_run32 : Option (Grid 12) := box12112_30_gram165_run32Rows.map Grid.ofRows
private theorem box12112_30_gram165_run32_eq : (box12112_30_gram165_run0.bind (run row12112Orientation.signs 18 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532)) = box12112_30_gram165_run32 := by decide +kernel

private theorem box12112_30_gram165_run : box12112_30_gram161_right.bind (run row12112Orientation.signs 50 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532b43242514031431054bab263b372b532b432403143104298b2639263b372936240319283b2635163b372936265325132438192867283b2635382b37286328132) = box12112_30_gram165_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532b43242514031431054bab263b372b532b432403143104298b2639263b372936240319283b2635163b372936265325132438192867283b2635382b37286328132 box12112_30_gram165_run0_eq (box12112_30_gram165_run32_eq)

def box12112_30_gram165 : Tree 12 := .close 50 0x42b3b46342636453425343b2b3724231432154ba4296b453645343b24251431054bab532b43242514031431054bab263b372b532b432403143104298b2639263b372936240319283b2635163b372936265325132438192867283b2635382b37286328132
private theorem box12112_30_gram165_checked : box12112_30_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram165_run (by decide +kernel)

def box12112_30_gram161 : Tree 12 := .split 7 0xb263b372b276b165768386326132 2 8 (-129671917505112) box12112_30_gram162 box12112_30_gram165
private theorem box12112_30_gram161_checked : box12112_30_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram160_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram161_run box12112_30_gram161_left_eq box12112_30_gram161_right_eq box12112_30_gram162_checked box12112_30_gram165_checked

private def box12112_30_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram160_right.bind (run row12112Orientation.signs 5 0xb263b372b276b1657683))).map Grid.toRows)
private def box12112_30_gram166_run0 : Option (Grid 12) := box12112_30_gram166_run0Rows.map Grid.ofRows
private theorem box12112_30_gram166_run0_eq : (box12112_30_gram160_right.bind (run row12112Orientation.signs 5 0xb263b372b276b1657683)) = box12112_30_gram166_run0 := by decide +kernel

private theorem box12112_30_gram166_run : box12112_30_gram160_right.bind (run row12112Orientation.signs 5 0xb263b372b276b1657683) = box12112_30_gram166_run0 :=
  box12112_30_gram166_run0_eq

private def box12112_30_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram166_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram166_left : Option (Grid 12) := box12112_30_gram166_leftRows.map Grid.ofRows
private theorem box12112_30_gram166_left_eq : splitChild? row12112Orientation.signs box12112_30_gram166_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram166_left := by decide +kernel

private def box12112_30_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram166_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram166_right : Option (Grid 12) := box12112_30_gram166_rightRows.map Grid.ofRows
private theorem box12112_30_gram166_right_eq : splitChild? row12112Orientation.signs box12112_30_gram166_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram166_right := by decide +kernel

private def box12112_30_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram166_left.bind (run row12112Orientation.signs 19 0xa285b263b372a8b5b873b263b372b832b532b263b372b263b37292867283b2635382b3728632))).map Grid.toRows)
private def box12112_30_gram167_run0 : Option (Grid 12) := box12112_30_gram167_run0Rows.map Grid.ofRows
private theorem box12112_30_gram167_run0_eq : (box12112_30_gram166_left.bind (run row12112Orientation.signs 19 0xa285b263b372a8b5b873b263b372b832b532b263b372b263b37292867283b2635382b3728632)) = box12112_30_gram167_run0 := by decide +kernel

private theorem box12112_30_gram167_run : box12112_30_gram166_left.bind (run row12112Orientation.signs 19 0xa285b263b372a8b5b873b263b372b832b532b263b372b263b37292867283b2635382b3728632) = box12112_30_gram167_run0 :=
  box12112_30_gram167_run0_eq

private def box12112_30_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram167_run0 0 0 2 3 (35853926302227) false).map Grid.toRows)
private def box12112_30_gram167_left : Option (Grid 12) := box12112_30_gram167_leftRows.map Grid.ofRows
private theorem box12112_30_gram167_left_eq : splitChild? row12112Orientation.signs box12112_30_gram167_run0 0 0 2 3 (35853926302227) false = box12112_30_gram167_left := by decide +kernel

private def box12112_30_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram167_run0 0 0 2 3 (35853926302227) true).map Grid.toRows)
private def box12112_30_gram167_right : Option (Grid 12) := box12112_30_gram167_rightRows.map Grid.ofRows
private theorem box12112_30_gram167_right_eq : splitChild? row12112Orientation.signs box12112_30_gram167_run0 0 0 2 3 (35853926302227) true = box12112_30_gram167_right := by decide +kernel

private def box12112_30_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram167_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132713251327283b26381322130))).map Grid.toRows)
private def box12112_30_gram168_run0 : Option (Grid 12) := box12112_30_gram168_run0Rows.map Grid.ofRows
private theorem box12112_30_gram168_run0_eq : (box12112_30_gram167_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132713251327283b26381322130)) = box12112_30_gram168_run0 := by decide +kernel

private theorem box12112_30_gram168_run : box12112_30_gram167_left.bind (run row12112Orientation.signs 18 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132713251327283b26381322130) = box12112_30_gram168_run0 :=
  box12112_30_gram168_run0_eq

def box12112_30_gram168 : Tree 12 := .close 18 0x51baa1b8a187a8b5a7b5b873b563b372b83275326532b132713251327283b26381322130
private theorem box12112_30_gram168_checked : box12112_30_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram167_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram168_run (by decide +kernel)

private def box12112_30_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram167_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130))).map Grid.toRows)
private def box12112_30_gram169_run0 : Option (Grid 12) := box12112_30_gram169_run0Rows.map Grid.ofRows
private theorem box12112_30_gram169_run0_eq : (box12112_30_gram167_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130)) = box12112_30_gram169_run0 := by decide +kernel

private theorem box12112_30_gram169_run : box12112_30_gram167_right.bind (run row12112Orientation.signs 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130) = box12112_30_gram169_run0 :=
  box12112_30_gram169_run0_eq

def box12112_30_gram169 : Tree 12 := .close 16 0x51baa1b8a8b5b1a5a194b56353829182a152b832b5326532b132813251322130
private theorem box12112_30_gram169_checked : box12112_30_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram167_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram169_run (by decide +kernel)

def box12112_30_gram167 : Tree 12 := .split 19 0xa285b263b372a8b5b873b263b372b832b532b263b372b263b37292867283b2635382b3728632 2 3 (35853926302227) box12112_30_gram168 box12112_30_gram169
private theorem box12112_30_gram167_checked : box12112_30_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram166_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram167_run box12112_30_gram167_left_eq box12112_30_gram167_right_eq box12112_30_gram168_checked box12112_30_gram169_checked

private def box12112_30_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram166_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b1324251431054bab263a253b372b43240314310a3b5b563b263b37240314298a3b7a7b5b563b2635163b372753265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_30_gram170_run0 : Option (Grid 12) := box12112_30_gram170_run0Rows.map Grid.ofRows
private theorem box12112_30_gram170_run0_eq : (box12112_30_gram166_right.bind (run row12112Orientation.signs 32 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b1324251431054bab263a253b372b43240314310a3b5b563b263b37240314298a3b7a7b5b563b2635163b372753265325132438192867283b2635382b37286328132)) = box12112_30_gram170_run0 := by decide +kernel

private def box12112_30_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram170_run0.bind (run row12112Orientation.signs 13 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b132))).map Grid.toRows)
private def box12112_30_gram170_run32 : Option (Grid 12) := box12112_30_gram170_run32Rows.map Grid.ofRows
private theorem box12112_30_gram170_run32_eq : (box12112_30_gram170_run0.bind (run row12112Orientation.signs 13 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b132)) = box12112_30_gram170_run32 := by decide +kernel

private theorem box12112_30_gram170_run : box12112_30_gram166_right.bind (run row12112Orientation.signs 45 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b1324251431054bab263a253b372b43240314310a3b5b563b263b37240314298a3b7a7b5b563b2635163b372753265325132438192867283b2635382b37286328132) = box12112_30_gram170_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b1324251431054bab263a253b372b43240314310a3b5b563b263b37240314298a3b7a7b5b563b2635163b372753265325132438192867283b2635382b37286328132 box12112_30_gram170_run0_eq (box12112_30_gram170_run32_eq)

def box12112_30_gram170 : Tree 12 := .close 45 0x543151baa1b8a8b5b1a4b873b45343b2b372a152b832b532b1324251431054bab263a253b372b43240314310a3b5b563b263b37240314298a3b7a7b5b563b2635163b372753265325132438192867283b2635382b37286328132
private theorem box12112_30_gram170_checked : box12112_30_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram166_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram170_run (by decide +kernel)

def box12112_30_gram166 : Tree 12 := .split 5 0xb263b372b276b1657683 2 8 (-129671917505112) box12112_30_gram167 box12112_30_gram170
private theorem box12112_30_gram166_checked : box12112_30_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram160_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram166_run box12112_30_gram166_left_eq box12112_30_gram166_right_eq box12112_30_gram167_checked box12112_30_gram170_checked

def box12112_30_gram160 : Tree 12 := .split 7 0x8163863242107283865265322130 3 6 (-36849439290305) box12112_30_gram161 box12112_30_gram166
private theorem box12112_30_gram160_checked : box12112_30_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram160_run box12112_30_gram160_left_eq box12112_30_gram160_right_eq box12112_30_gram161_checked box12112_30_gram166_checked

private def box12112_30_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram159_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_30_gram171_run0 : Option (Grid 12) := box12112_30_gram171_run0Rows.map Grid.ofRows
private theorem box12112_30_gram171_run0_eq : (box12112_30_gram159_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_30_gram171_run0 := by decide +kernel

private theorem box12112_30_gram171_run : box12112_30_gram159_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_30_gram171_run0 :=
  box12112_30_gram171_run0_eq

private def box12112_30_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram171_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram171_left : Option (Grid 12) := box12112_30_gram171_leftRows.map Grid.ofRows
private theorem box12112_30_gram171_left_eq : splitChild? row12112Orientation.signs box12112_30_gram171_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram171_left := by decide +kernel

private def box12112_30_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram171_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram171_right : Option (Grid 12) := box12112_30_gram171_rightRows.map Grid.ofRows
private theorem box12112_30_gram171_right_eq : splitChild? row12112Orientation.signs box12112_30_gram171_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram171_right := by decide +kernel

private def box12112_30_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram171_left.bind (run row12112Orientation.signs 5 0x81638673763261326032))).map Grid.toRows)
private def box12112_30_gram172_run0 : Option (Grid 12) := box12112_30_gram172_run0Rows.map Grid.ofRows
private theorem box12112_30_gram172_run0_eq : (box12112_30_gram171_left.bind (run row12112Orientation.signs 5 0x81638673763261326032)) = box12112_30_gram172_run0 := by decide +kernel

private theorem box12112_30_gram172_run : box12112_30_gram171_left.bind (run row12112Orientation.signs 5 0x81638673763261326032) = box12112_30_gram172_run0 :=
  box12112_30_gram172_run0_eq

private def box12112_30_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram172_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram172_left : Option (Grid 12) := box12112_30_gram172_leftRows.map Grid.ofRows
private theorem box12112_30_gram172_left_eq : splitChild? row12112Orientation.signs box12112_30_gram172_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram172_left := by decide +kernel

private def box12112_30_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram172_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram172_right : Option (Grid 12) := box12112_30_gram172_rightRows.map Grid.ofRows
private theorem box12112_30_gram172_right_eq : splitChild? row12112Orientation.signs box12112_30_gram172_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram172_right := by decide +kernel

private def box12112_30_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram172_left.bind (run row12112Orientation.signs 28 0x6184648384638692436184906480431081969286908680638692408192639362849192719071903191728132713270329286728381638632))).map Grid.toRows)
private def box12112_30_gram173_run0 : Option (Grid 12) := box12112_30_gram173_run0Rows.map Grid.ofRows
private theorem box12112_30_gram173_run0_eq : (box12112_30_gram172_left.bind (run row12112Orientation.signs 28 0x6184648384638692436184906480431081969286908680638692408192639362849192719071903191728132713270329286728381638632)) = box12112_30_gram173_run0 := by decide +kernel

private theorem box12112_30_gram173_run : box12112_30_gram172_left.bind (run row12112Orientation.signs 28 0x6184648384638692436184906480431081969286908680638692408192639362849192719071903191728132713270329286728381638632) = box12112_30_gram173_run0 :=
  box12112_30_gram173_run0_eq

def box12112_30_gram173 : Tree 12 := .close 28 0x6184648384638692436184906480431081969286908680638692408192639362849192719071903191728132713270329286728381638632
private theorem box12112_30_gram173_checked : box12112_30_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram173_run (by decide +kernel)

private def box12112_30_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram172_right.bind (run row12112Orientation.signs 26 0x84324281846132614321849084964296619464804081849191729271907190868073917290627132703292719286728386328132))).map Grid.toRows)
private def box12112_30_gram174_run0 : Option (Grid 12) := box12112_30_gram174_run0Rows.map Grid.ofRows
private theorem box12112_30_gram174_run0_eq : (box12112_30_gram172_right.bind (run row12112Orientation.signs 26 0x84324281846132614321849084964296619464804081849191729271907190868073917290627132703292719286728386328132)) = box12112_30_gram174_run0 := by decide +kernel

private theorem box12112_30_gram174_run : box12112_30_gram172_right.bind (run row12112Orientation.signs 26 0x84324281846132614321849084964296619464804081849191729271907190868073917290627132703292719286728386328132) = box12112_30_gram174_run0 :=
  box12112_30_gram174_run0_eq

def box12112_30_gram174 : Tree 12 := .close 26 0x84324281846132614321849084964296619464804081849191729271907190868073917290627132703292719286728386328132
private theorem box12112_30_gram174_checked : box12112_30_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram174_run (by decide +kernel)

def box12112_30_gram172 : Tree 12 := .split 5 0x81638673763261326032 2 8 (-129671917505112) box12112_30_gram173 box12112_30_gram174
private theorem box12112_30_gram172_checked : box12112_30_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram172_run box12112_30_gram172_left_eq box12112_30_gram172_right_eq box12112_30_gram173_checked box12112_30_gram174_checked

private def box12112_30_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram171_right.bind (run row12112Orientation.signs 6 0x867381638652763265326132))).map Grid.toRows)
private def box12112_30_gram175_run0 : Option (Grid 12) := box12112_30_gram175_run0Rows.map Grid.ofRows
private theorem box12112_30_gram175_run0_eq : (box12112_30_gram171_right.bind (run row12112Orientation.signs 6 0x867381638652763265326132)) = box12112_30_gram175_run0 := by decide +kernel

private theorem box12112_30_gram175_run : box12112_30_gram171_right.bind (run row12112Orientation.signs 6 0x867381638652763265326132) = box12112_30_gram175_run0 :=
  box12112_30_gram175_run0_eq

private def box12112_30_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram175_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram175_left : Option (Grid 12) := box12112_30_gram175_leftRows.map Grid.ofRows
private theorem box12112_30_gram175_left_eq : splitChild? row12112Orientation.signs box12112_30_gram175_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram175_left := by decide +kernel

private def box12112_30_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram175_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram175_right : Option (Grid 12) := box12112_30_gram175_rightRows.map Grid.ofRows
private theorem box12112_30_gram175_right_eq : splitChild? row12112Orientation.signs box12112_30_gram175_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram175_right := by decide +kernel

private def box12112_30_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram175_left.bind (run row12112Orientation.signs 8 0x84919172813271329286728381638632))).map Grid.toRows)
private def box12112_30_gram176_run0 : Option (Grid 12) := box12112_30_gram176_run0Rows.map Grid.ofRows
private theorem box12112_30_gram176_run0_eq : (box12112_30_gram175_left.bind (run row12112Orientation.signs 8 0x84919172813271329286728381638632)) = box12112_30_gram176_run0 := by decide +kernel

private theorem box12112_30_gram176_run : box12112_30_gram175_left.bind (run row12112Orientation.signs 8 0x84919172813271329286728381638632) = box12112_30_gram176_run0 :=
  box12112_30_gram176_run0_eq

private def box12112_30_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram176_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram176_left : Option (Grid 12) := box12112_30_gram176_leftRows.map Grid.ofRows
private theorem box12112_30_gram176_left_eq : splitChild? row12112Orientation.signs box12112_30_gram176_run0 0 0 2 3 (47809034999479) false = box12112_30_gram176_left := by decide +kernel

private def box12112_30_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram176_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram176_right : Option (Grid 12) := box12112_30_gram176_rightRows.map Grid.ofRows
private theorem box12112_30_gram176_right_eq : splitChild? row12112Orientation.signs box12112_30_gram176_run0 0 0 2 3 (47809034999479) true = box12112_30_gram176_right := by decide +kernel

private def box12112_30_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram176_left.bind (run row12112Orientation.signs 23 0x98629271864184906480805250328491408190715063538291729062806286328132713261327032603292712130))).map Grid.toRows)
private def box12112_30_gram177_run0 : Option (Grid 12) := box12112_30_gram177_run0Rows.map Grid.ofRows
private theorem box12112_30_gram177_run0_eq : (box12112_30_gram176_left.bind (run row12112Orientation.signs 23 0x98629271864184906480805250328491408190715063538291729062806286328132713261327032603292712130)) = box12112_30_gram177_run0 := by decide +kernel

private theorem box12112_30_gram177_run : box12112_30_gram176_left.bind (run row12112Orientation.signs 23 0x98629271864184906480805250328491408190715063538291729062806286328132713261327032603292712130) = box12112_30_gram177_run0 :=
  box12112_30_gram177_run0_eq

def box12112_30_gram177 : Tree 12 := .close 23 0x98629271864184906480805250328491408190715063538291729062806286328132713261327032603292712130
private theorem box12112_30_gram177_checked : box12112_30_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram177_run (by decide +kernel)

private def box12112_30_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram176_right.bind (run row12112Orientation.signs 16 0x6194648386928491439192718196928672839183936286328132613292712130))).map Grid.toRows)
private def box12112_30_gram178_run0 : Option (Grid 12) := box12112_30_gram178_run0Rows.map Grid.ofRows
private theorem box12112_30_gram178_run0_eq : (box12112_30_gram176_right.bind (run row12112Orientation.signs 16 0x6194648386928491439192718196928672839183936286328132613292712130)) = box12112_30_gram178_run0 := by decide +kernel

private theorem box12112_30_gram178_run : box12112_30_gram176_right.bind (run row12112Orientation.signs 16 0x6194648386928491439192718196928672839183936286328132613292712130) = box12112_30_gram178_run0 :=
  box12112_30_gram178_run0_eq

def box12112_30_gram178 : Tree 12 := .close 16 0x6194648386928491439192718196928672839183936286328132613292712130
private theorem box12112_30_gram178_checked : box12112_30_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram178_run (by decide +kernel)

def box12112_30_gram176 : Tree 12 := .split 8 0x84919172813271329286728381638632 2 3 (47809034999479) box12112_30_gram177 box12112_30_gram178
private theorem box12112_30_gram176_checked : box12112_30_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram176_run box12112_30_gram176_left_eq box12112_30_gram176_right_eq box12112_30_gram177_checked box12112_30_gram178_checked

private def box12112_30_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram175_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b3729286b276b1657683728353828632))).map Grid.toRows)
private def box12112_30_gram179_run0 : Option (Grid 12) := box12112_30_gram179_run0Rows.map Grid.ofRows
private theorem box12112_30_gram179_run0_eq : (box12112_30_gram175_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b3729286b276b1657683728353828632)) = box12112_30_gram179_run0 := by decide +kernel

private theorem box12112_30_gram179_run : box12112_30_gram175_right.bind (run row12112Orientation.signs 14 0xb372b263b372b263b372b263b3729286b276b1657683728353828632) = box12112_30_gram179_run0 :=
  box12112_30_gram179_run0_eq

private def box12112_30_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram179_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram179_left : Option (Grid 12) := box12112_30_gram179_leftRows.map Grid.ofRows
private theorem box12112_30_gram179_left_eq : splitChild? row12112Orientation.signs box12112_30_gram179_run0 0 0 2 3 (47809034999479) false = box12112_30_gram179_left := by decide +kernel

private def box12112_30_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram179_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram179_right : Option (Grid 12) := box12112_30_gram179_rightRows.map Grid.ofRows
private theorem box12112_30_gram179_right_eq : splitChild? row12112Orientation.signs box12112_30_gram179_run0 0 0 2 3 (47809034999479) true = box12112_30_gram179_right := by decide +kernel

private def box12112_30_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram179_left.bind (run row12112Orientation.signs 9 0xb1a5a19491825182b532b132813251322130))).map Grid.toRows)
private def box12112_30_gram180_run0 : Option (Grid 12) := box12112_30_gram180_run0Rows.map Grid.ofRows
private theorem box12112_30_gram180_run0_eq : (box12112_30_gram179_left.bind (run row12112Orientation.signs 9 0xb1a5a19491825182b532b132813251322130)) = box12112_30_gram180_run0 := by decide +kernel

private theorem box12112_30_gram180_run : box12112_30_gram179_left.bind (run row12112Orientation.signs 9 0xb1a5a19491825182b532b132813251322130) = box12112_30_gram180_run0 :=
  box12112_30_gram180_run0_eq

def box12112_30_gram180 : Tree 12 := .close 9 0xb1a5a19491825182b532b132813251322130
private theorem box12112_30_gram180_checked : box12112_30_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram180_run (by decide +kernel)

private def box12112_30_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram179_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130))).map Grid.toRows)
private def box12112_30_gram181_run0 : Option (Grid 12) := box12112_30_gram181_run0Rows.map Grid.ofRows
private theorem box12112_30_gram181_run0_eq : (box12112_30_gram179_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130)) = box12112_30_gram181_run0 := by decide +kernel

private theorem box12112_30_gram181_run : box12112_30_gram179_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563538291825182b3726532b132813251322130) = box12112_30_gram181_run0 :=
  box12112_30_gram181_run0_eq

def box12112_30_gram181 : Tree 12 := .close 12 0xb1a5a194b563538291825182b3726532b132813251322130
private theorem box12112_30_gram181_checked : box12112_30_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram181_run (by decide +kernel)

def box12112_30_gram179 : Tree 12 := .split 14 0xb372b263b372b263b372b263b3729286b276b1657683728353828632 2 3 (47809034999479) box12112_30_gram180 box12112_30_gram181
private theorem box12112_30_gram179_checked : box12112_30_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram175_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram179_run box12112_30_gram179_left_eq box12112_30_gram179_right_eq box12112_30_gram180_checked box12112_30_gram181_checked

def box12112_30_gram175 : Tree 12 := .split 6 0x867381638652763265326132 2 8 (-129671917505112) box12112_30_gram176 box12112_30_gram179
private theorem box12112_30_gram175_checked : box12112_30_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram175_run box12112_30_gram175_left_eq box12112_30_gram175_right_eq box12112_30_gram176_checked box12112_30_gram179_checked

def box12112_30_gram171 : Tree 12 := .split 2 0x72832130 3 6 (-36849439290305) box12112_30_gram172 box12112_30_gram175
private theorem box12112_30_gram171_checked : box12112_30_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram159_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram171_run box12112_30_gram171_left_eq box12112_30_gram171_right_eq box12112_30_gram172_checked box12112_30_gram175_checked

def box12112_30_gram159 : Tree 12 := .split 0 0x0 2 3 (41831480650853) box12112_30_gram160 box12112_30_gram171
theorem box12112_30_gram159_checked : box12112_30_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram121_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram159_run box12112_30_gram159_left_eq box12112_30_gram159_right_eq box12112_30_gram160_checked box12112_30_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
