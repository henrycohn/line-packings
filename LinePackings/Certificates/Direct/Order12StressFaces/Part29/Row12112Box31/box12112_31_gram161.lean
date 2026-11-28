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
private theorem box12112_31_gram161_run : box12112_31_gram123_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram123_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram123_right

private def box12112_31_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram123_right 0 0 2 3 (42237112476109) false).map Grid.toRows)
private def box12112_31_gram161_left : Option (Grid 12) := box12112_31_gram161_leftRows.map Grid.ofRows
private theorem box12112_31_gram161_left_eq : splitChild? row12112Orientation.signs box12112_31_gram123_right 0 0 2 3 (42237112476109) false = box12112_31_gram161_left := by decide +kernel

private def box12112_31_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram123_right 0 0 2 3 (42237112476109) true).map Grid.toRows)
private def box12112_31_gram161_right : Option (Grid 12) := box12112_31_gram161_rightRows.map Grid.ofRows
private theorem box12112_31_gram161_right_eq : splitChild? row12112Orientation.signs box12112_31_gram123_right 0 0 2 3 (42237112476109) true = box12112_31_gram161_right := by decide +kernel

private def box12112_31_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram161_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130))).map Grid.toRows)
private def box12112_31_gram162_run0 : Option (Grid 12) := box12112_31_gram162_run0Rows.map Grid.ofRows
private theorem box12112_31_gram162_run0_eq : (box12112_31_gram161_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130)) = box12112_31_gram162_run0 := by decide +kernel

private theorem box12112_31_gram162_run : box12112_31_gram161_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130) = box12112_31_gram162_run0 :=
  box12112_31_gram162_run0_eq

private def box12112_31_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram162_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram162_left : Option (Grid 12) := box12112_31_gram162_leftRows.map Grid.ofRows
private theorem box12112_31_gram162_left_eq : splitChild? row12112Orientation.signs box12112_31_gram162_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram162_left := by decide +kernel

private def box12112_31_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram162_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram162_right : Option (Grid 12) := box12112_31_gram162_rightRows.map Grid.ofRows
private theorem box12112_31_gram162_right_eq : splitChild? row12112Orientation.signs box12112_31_gram162_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram162_right := by decide +kernel

private def box12112_31_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram162_left.bind (run row12112Orientation.signs 13 0xb263b372b263b163b372b263b372b263b372b276768386326132))).map Grid.toRows)
private def box12112_31_gram163_run0 : Option (Grid 12) := box12112_31_gram163_run0Rows.map Grid.ofRows
private theorem box12112_31_gram163_run0_eq : (box12112_31_gram162_left.bind (run row12112Orientation.signs 13 0xb263b372b263b163b372b263b372b263b372b276768386326132)) = box12112_31_gram163_run0 := by decide +kernel

private theorem box12112_31_gram163_run : box12112_31_gram162_left.bind (run row12112Orientation.signs 13 0xb263b372b263b163b372b263b372b263b372b276768386326132) = box12112_31_gram163_run0 :=
  box12112_31_gram163_run0_eq

private def box12112_31_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram163_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram163_left : Option (Grid 12) := box12112_31_gram163_leftRows.map Grid.ofRows
private theorem box12112_31_gram163_left_eq : splitChild? row12112Orientation.signs box12112_31_gram163_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram163_left := by decide +kernel

private def box12112_31_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram163_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram163_right : Option (Grid 12) := box12112_31_gram163_rightRows.map Grid.ofRows
private theorem box12112_31_gram163_right_eq : splitChild? row12112Orientation.signs box12112_31_gram163_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram163_right := by decide +kernel

private def box12112_31_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram163_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3729286728353828632))).map Grid.toRows)
private def box12112_31_gram164_run0 : Option (Grid 12) := box12112_31_gram164_run0Rows.map Grid.ofRows
private theorem box12112_31_gram164_run0_eq : (box12112_31_gram163_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3729286728353828632)) = box12112_31_gram164_run0 := by decide +kernel

private theorem box12112_31_gram164_run : box12112_31_gram163_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3729286728353828632) = box12112_31_gram164_run0 :=
  box12112_31_gram164_run0_eq

private def box12112_31_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram164_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram164_left : Option (Grid 12) := box12112_31_gram164_leftRows.map Grid.ofRows
private theorem box12112_31_gram164_left_eq : splitChild? row12112Orientation.signs box12112_31_gram164_run0 0 0 2 3 (36331608302049) false = box12112_31_gram164_left := by decide +kernel

private def box12112_31_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram164_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram164_right : Option (Grid 12) := box12112_31_gram164_rightRows.map Grid.ofRows
private theorem box12112_31_gram164_right_eq : splitChild? row12112Orientation.signs box12112_31_gram164_run0 0 0 2 3 (36331608302049) true = box12112_31_gram164_right := by decide +kernel

private def box12112_31_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram164_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b194a194b873b972b3729172b962b832b532b132b26392635163b37293627532928692837283b2635382936286328132713261322130))).map Grid.toRows)
private def box12112_31_gram165_run0 : Option (Grid 12) := box12112_31_gram165_run0Rows.map Grid.ofRows
private theorem box12112_31_gram165_run0_eq : (box12112_31_gram164_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b194a194b873b972b3729172b962b832b532b132b26392635163b37293627532928692837283b2635382936286328132713261322130)) = box12112_31_gram165_run0 := by decide +kernel

private theorem box12112_31_gram165_run : box12112_31_gram164_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b194a194b873b972b3729172b962b832b532b132b26392635163b37293627532928692837283b2635382936286328132713261322130) = box12112_31_gram165_run0 :=
  box12112_31_gram165_run0_eq

def box12112_31_gram165 : Tree 12 := .close 32 0x51baa1b8a187a8b5a7b5b194a194b873b972b3729172b962b832b532b132b26392635163b37293627532928692837283b2635382936286328132713261322130
private theorem box12112_31_gram165_checked : box12112_31_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram164_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram165_run (by decide +kernel)

private def box12112_31_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram164_right.bind (run row12112Orientation.signs 26 0xb1a5a194b563a9829172b5325132a8b1b871a251b3219286b1a5a19453829182b372b8328632b5326532b1328132713251322130))).map Grid.toRows)
private def box12112_31_gram166_run0 : Option (Grid 12) := box12112_31_gram166_run0Rows.map Grid.ofRows
private theorem box12112_31_gram166_run0_eq : (box12112_31_gram164_right.bind (run row12112Orientation.signs 26 0xb1a5a194b563a9829172b5325132a8b1b871a251b3219286b1a5a19453829182b372b8328632b5326532b1328132713251322130)) = box12112_31_gram166_run0 := by decide +kernel

private theorem box12112_31_gram166_run : box12112_31_gram164_right.bind (run row12112Orientation.signs 26 0xb1a5a194b563a9829172b5325132a8b1b871a251b3219286b1a5a19453829182b372b8328632b5326532b1328132713251322130) = box12112_31_gram166_run0 :=
  box12112_31_gram166_run0_eq

def box12112_31_gram166 : Tree 12 := .close 26 0xb1a5a194b563a9829172b5325132a8b1b871a251b3219286b1a5a19453829182b372b8328632b5326532b1328132713251322130
private theorem box12112_31_gram166_checked : box12112_31_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram166_run (by decide +kernel)

def box12112_31_gram164 : Tree 12 := .split 8 0xb263b372b263b3729286728353828632 2 3 (36331608302049) box12112_31_gram165 box12112_31_gram166
private theorem box12112_31_gram164_checked : box12112_31_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram163_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram164_run box12112_31_gram164_left_eq box12112_31_gram164_right_eq box12112_31_gram165_checked box12112_31_gram166_checked

private def box12112_31_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram163_right.bind (run row12112Orientation.signs 32 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b3724251431054bab532b43242514031431054bab263b372b532b43240314310b263b372403142989283b2635163b372936265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_31_gram167_run0 : Option (Grid 12) := box12112_31_gram167_run0Rows.map Grid.ofRows
private theorem box12112_31_gram167_run0_eq : (box12112_31_gram163_right.bind (run row12112Orientation.signs 32 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b3724251431054bab532b43242514031431054bab263b372b532b43240314310b263b372403142989283b2635163b372936265325132438192867283b2635382b37286328132)) = box12112_31_gram167_run0 := by decide +kernel

private def box12112_31_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram167_run0.bind (run row12112Orientation.signs 19 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b37242514310))).map Grid.toRows)
private def box12112_31_gram167_run32 : Option (Grid 12) := box12112_31_gram167_run32Rows.map Grid.ofRows
private theorem box12112_31_gram167_run32_eq : (box12112_31_gram167_run0.bind (run row12112Orientation.signs 19 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b37242514310)) = box12112_31_gram167_run32 := by decide +kernel

private theorem box12112_31_gram167_run : box12112_31_gram163_right.bind (run row12112Orientation.signs 51 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b3724251431054bab532b43242514031431054bab263b372b532b43240314310b263b372403142989283b2635163b372936265325132438192867283b2635382b37286328132) = box12112_31_gram167_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b3724251431054bab532b43242514031431054bab263b372b532b43240314310b263b372403142989283b2635163b372936265325132438192867283b2635382b37286328132 box12112_31_gram167_run0_eq (box12112_31_gram167_run32_eq)

def box12112_31_gram167 : Tree 12 := .close 51 0xb432436142316184846342638453645343b24231432154ba4296b453645343b2b3724251431054bab532b43242514031431054bab263b372b532b43240314310b263b372403142989283b2635163b372936265325132438192867283b2635382b37286328132
private theorem box12112_31_gram167_checked : box12112_31_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram163_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram167_run (by decide +kernel)

def box12112_31_gram163 : Tree 12 := .split 13 0xb263b372b263b163b372b263b372b263b372b276768386326132 2 8 (-129858983812954) box12112_31_gram164 box12112_31_gram167
private theorem box12112_31_gram163_checked : box12112_31_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram162_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram163_run box12112_31_gram163_left_eq box12112_31_gram163_right_eq box12112_31_gram164_checked box12112_31_gram167_checked

private def box12112_31_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram162_right.bind (run row12112Orientation.signs 9 0xb263b163b372b263b372b276768386326132))).map Grid.toRows)
private def box12112_31_gram168_run0 : Option (Grid 12) := box12112_31_gram168_run0Rows.map Grid.ofRows
private theorem box12112_31_gram168_run0_eq : (box12112_31_gram162_right.bind (run row12112Orientation.signs 9 0xb263b163b372b263b372b276768386326132)) = box12112_31_gram168_run0 := by decide +kernel

private theorem box12112_31_gram168_run : box12112_31_gram162_right.bind (run row12112Orientation.signs 9 0xb263b163b372b263b372b276768386326132) = box12112_31_gram168_run0 :=
  box12112_31_gram168_run0_eq

private def box12112_31_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram168_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram168_left : Option (Grid 12) := box12112_31_gram168_leftRows.map Grid.ofRows
private theorem box12112_31_gram168_left_eq : splitChild? row12112Orientation.signs box12112_31_gram168_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram168_left := by decide +kernel

private def box12112_31_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram168_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram168_right : Option (Grid 12) := box12112_31_gram168_rightRows.map Grid.ofRows
private theorem box12112_31_gram168_right_eq : splitChild? row12112Orientation.signs box12112_31_gram168_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram168_right := by decide +kernel

private def box12112_31_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram168_left.bind (run row12112Orientation.signs 2 0x72835382))).map Grid.toRows)
private def box12112_31_gram169_run0 : Option (Grid 12) := box12112_31_gram169_run0Rows.map Grid.ofRows
private theorem box12112_31_gram169_run0_eq : (box12112_31_gram168_left.bind (run row12112Orientation.signs 2 0x72835382)) = box12112_31_gram169_run0 := by decide +kernel

private theorem box12112_31_gram169_run : box12112_31_gram168_left.bind (run row12112Orientation.signs 2 0x72835382) = box12112_31_gram169_run0 :=
  box12112_31_gram169_run0_eq

private def box12112_31_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram169_run0 0 0 2 3 (36331608302049) false).map Grid.toRows)
private def box12112_31_gram169_left : Option (Grid 12) := box12112_31_gram169_leftRows.map Grid.ofRows
private theorem box12112_31_gram169_left_eq : splitChild? row12112Orientation.signs box12112_31_gram169_run0 0 0 2 3 (36331608302049) false = box12112_31_gram169_left := by decide +kernel

private def box12112_31_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram169_run0 0 0 2 3 (36331608302049) true).map Grid.toRows)
private def box12112_31_gram169_right : Option (Grid 12) := box12112_31_gram169_rightRows.map Grid.ofRows
private theorem box12112_31_gram169_right_eq : splitChild? row12112Orientation.signs box12112_31_gram169_run0 0 0 2 3 (36331608302049) true = box12112_31_gram169_right := by decide +kernel

private def box12112_31_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram169_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327283b2635382b372813251322130))).map Grid.toRows)
private def box12112_31_gram170_run0 : Option (Grid 12) := box12112_31_gram170_run0Rows.map Grid.ofRows
private theorem box12112_31_gram170_run0_eq : (box12112_31_gram169_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327283b2635382b372813251322130)) = box12112_31_gram170_run0 := by decide +kernel

private theorem box12112_31_gram170_run : box12112_31_gram169_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327283b2635382b372813251322130) = box12112_31_gram170_run0 :=
  box12112_31_gram170_run0_eq

def box12112_31_gram170 : Tree 12 := .close 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327283b2635382b372813251322130
private theorem box12112_31_gram170_checked : box12112_31_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram170_run (by decide +kernel)

private def box12112_31_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram169_right.bind (run row12112Orientation.signs 14 0xb1a5a194b563b37291726532b13271329286b263b372863251322130))).map Grid.toRows)
private def box12112_31_gram171_run0 : Option (Grid 12) := box12112_31_gram171_run0Rows.map Grid.ofRows
private theorem box12112_31_gram171_run0_eq : (box12112_31_gram169_right.bind (run row12112Orientation.signs 14 0xb1a5a194b563b37291726532b13271329286b263b372863251322130)) = box12112_31_gram171_run0 := by decide +kernel

private theorem box12112_31_gram171_run : box12112_31_gram169_right.bind (run row12112Orientation.signs 14 0xb1a5a194b563b37291726532b13271329286b263b372863251322130) = box12112_31_gram171_run0 :=
  box12112_31_gram171_run0_eq

def box12112_31_gram171 : Tree 12 := .close 14 0xb1a5a194b563b37291726532b13271329286b263b372863251322130
private theorem box12112_31_gram171_checked : box12112_31_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram169_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram171_run (by decide +kernel)

def box12112_31_gram169 : Tree 12 := .split 2 0x72835382 2 3 (36331608302049) box12112_31_gram170 box12112_31_gram171
private theorem box12112_31_gram169_checked : box12112_31_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram169_run box12112_31_gram169_left_eq box12112_31_gram169_right_eq box12112_31_gram170_checked box12112_31_gram171_checked

private def box12112_31_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram168_right.bind (run row12112Orientation.signs 32 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372b832b532b43240314310a3b5a385a285b873b263b37240314298a8b59283b873b563b2635163b372936265325132438192867283b2635382b372b83286328132))).map Grid.toRows)
private def box12112_31_gram172_run0 : Option (Grid 12) := box12112_31_gram172_run0Rows.map Grid.ofRows
private theorem box12112_31_gram172_run0_eq : (box12112_31_gram168_right.bind (run row12112Orientation.signs 32 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372b832b532b43240314310a3b5a385a285b873b263b37240314298a8b59283b873b563b2635163b372936265325132438192867283b2635382b372b83286328132)) = box12112_31_gram172_run0 := by decide +kernel

private def box12112_31_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram172_run0.bind (run row12112Orientation.signs 16 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372))).map Grid.toRows)
private def box12112_31_gram172_run32 : Option (Grid 12) := box12112_31_gram172_run32Rows.map Grid.ofRows
private theorem box12112_31_gram172_run32_eq : (box12112_31_gram172_run0.bind (run row12112Orientation.signs 16 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372)) = box12112_31_gram172_run32 := by decide +kernel

private theorem box12112_31_gram172_run : box12112_31_gram168_right.bind (run row12112Orientation.signs 48 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372b832b532b43240314310a3b5a385a285b873b263b37240314298a8b59283b873b563b2635163b372936265325132438192867283b2635382b372b83286328132) = box12112_31_gram172_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372b832b532b43240314310a3b5a385a285b873b263b37240314298a8b59283b873b563b2635163b372936265325132438192867283b2635382b372b83286328132 box12112_31_gram172_run0_eq (box12112_31_gram172_run32_eq)

def box12112_31_gram172 : Tree 12 := .close 48 0x543151baa1b8b1a4b45343b2a182b432b1324251431054baa8b5a265a6b3b372b832b532b43240314310a3b5a385a285b873b263b37240314298a8b59283b873b563b2635163b372936265325132438192867283b2635382b372b83286328132
private theorem box12112_31_gram172_checked : box12112_31_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram168_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram172_run (by decide +kernel)

def box12112_31_gram168 : Tree 12 := .split 9 0xb263b163b372b263b372b276768386326132 2 8 (-129858983812954) box12112_31_gram169 box12112_31_gram172
private theorem box12112_31_gram168_checked : box12112_31_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram162_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram168_run box12112_31_gram168_left_eq box12112_31_gram168_right_eq box12112_31_gram169_checked box12112_31_gram172_checked

def box12112_31_gram162 : Tree 12 := .split 7 0x8163863242107283865265322130 3 6 (-36345323343147) box12112_31_gram163 box12112_31_gram168
private theorem box12112_31_gram162_checked : box12112_31_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram161_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram162_run box12112_31_gram162_left_eq box12112_31_gram162_right_eq box12112_31_gram163_checked box12112_31_gram168_checked

private def box12112_31_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram161_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_31_gram173_run0 : Option (Grid 12) := box12112_31_gram173_run0Rows.map Grid.ofRows
private theorem box12112_31_gram173_run0_eq : (box12112_31_gram161_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_31_gram173_run0 := by decide +kernel

private theorem box12112_31_gram173_run : box12112_31_gram161_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_31_gram173_run0 :=
  box12112_31_gram173_run0_eq

private def box12112_31_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram173_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram173_left : Option (Grid 12) := box12112_31_gram173_leftRows.map Grid.ofRows
private theorem box12112_31_gram173_left_eq : splitChild? row12112Orientation.signs box12112_31_gram173_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram173_left := by decide +kernel

private def box12112_31_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram173_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram173_right : Option (Grid 12) := box12112_31_gram173_rightRows.map Grid.ofRows
private theorem box12112_31_gram173_right_eq : splitChild? row12112Orientation.signs box12112_31_gram173_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram173_right := by decide +kernel

private def box12112_31_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram173_left.bind (run row12112Orientation.signs 5 0x81638673763261326032))).map Grid.toRows)
private def box12112_31_gram174_run0 : Option (Grid 12) := box12112_31_gram174_run0Rows.map Grid.ofRows
private theorem box12112_31_gram174_run0_eq : (box12112_31_gram173_left.bind (run row12112Orientation.signs 5 0x81638673763261326032)) = box12112_31_gram174_run0 := by decide +kernel

private theorem box12112_31_gram174_run : box12112_31_gram173_left.bind (run row12112Orientation.signs 5 0x81638673763261326032) = box12112_31_gram174_run0 :=
  box12112_31_gram174_run0_eq

private def box12112_31_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram174_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram174_left : Option (Grid 12) := box12112_31_gram174_leftRows.map Grid.ofRows
private theorem box12112_31_gram174_left_eq : splitChild? row12112Orientation.signs box12112_31_gram174_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram174_left := by decide +kernel

private def box12112_31_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram174_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram174_right : Option (Grid 12) := box12112_31_gram174_rightRows.map Grid.ofRows
private theorem box12112_31_gram174_right_eq : splitChild? row12112Orientation.signs box12112_31_gram174_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram174_right := by decide +kernel

private def box12112_31_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram174_left.bind (run row12112Orientation.signs 17 0x61946481849064804081849190718196917290627032927192867283816386328132))).map Grid.toRows)
private def box12112_31_gram175_run0 : Option (Grid 12) := box12112_31_gram175_run0Rows.map Grid.ofRows
private theorem box12112_31_gram175_run0_eq : (box12112_31_gram174_left.bind (run row12112Orientation.signs 17 0x61946481849064804081849190718196917290627032927192867283816386328132)) = box12112_31_gram175_run0 := by decide +kernel

private theorem box12112_31_gram175_run : box12112_31_gram174_left.bind (run row12112Orientation.signs 17 0x61946481849064804081849190718196917290627032927192867283816386328132) = box12112_31_gram175_run0 :=
  box12112_31_gram175_run0_eq

def box12112_31_gram175 : Tree 12 := .close 17 0x61946481849064804081849190718196917290627032927192867283816386328132
private theorem box12112_31_gram175_checked : box12112_31_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram174_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram175_run (by decide +kernel)

private def box12112_31_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram174_right.bind (run row12112Orientation.signs 28 0x8432428184613261432184904210849642966194648084914081917284919271907190868073917290627132703292719286728386328132))).map Grid.toRows)
private def box12112_31_gram176_run0 : Option (Grid 12) := box12112_31_gram176_run0Rows.map Grid.ofRows
private theorem box12112_31_gram176_run0_eq : (box12112_31_gram174_right.bind (run row12112Orientation.signs 28 0x8432428184613261432184904210849642966194648084914081917284919271907190868073917290627132703292719286728386328132)) = box12112_31_gram176_run0 := by decide +kernel

private theorem box12112_31_gram176_run : box12112_31_gram174_right.bind (run row12112Orientation.signs 28 0x8432428184613261432184904210849642966194648084914081917284919271907190868073917290627132703292719286728386328132) = box12112_31_gram176_run0 :=
  box12112_31_gram176_run0_eq

def box12112_31_gram176 : Tree 12 := .close 28 0x8432428184613261432184904210849642966194648084914081917284919271907190868073917290627132703292719286728386328132
private theorem box12112_31_gram176_checked : box12112_31_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram174_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram176_run (by decide +kernel)

def box12112_31_gram174 : Tree 12 := .split 5 0x81638673763261326032 2 8 (-129858983812954) box12112_31_gram175 box12112_31_gram176
private theorem box12112_31_gram174_checked : box12112_31_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram173_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram174_run box12112_31_gram174_left_eq box12112_31_gram174_right_eq box12112_31_gram175_checked box12112_31_gram176_checked

private def box12112_31_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram173_right.bind (run row12112Orientation.signs 6 0x867381638652763265326132))).map Grid.toRows)
private def box12112_31_gram177_run0 : Option (Grid 12) := box12112_31_gram177_run0Rows.map Grid.ofRows
private theorem box12112_31_gram177_run0_eq : (box12112_31_gram173_right.bind (run row12112Orientation.signs 6 0x867381638652763265326132)) = box12112_31_gram177_run0 := by decide +kernel

private theorem box12112_31_gram177_run : box12112_31_gram173_right.bind (run row12112Orientation.signs 6 0x867381638652763265326132) = box12112_31_gram177_run0 :=
  box12112_31_gram177_run0_eq

private def box12112_31_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram177_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram177_left : Option (Grid 12) := box12112_31_gram177_leftRows.map Grid.ofRows
private theorem box12112_31_gram177_left_eq : splitChild? row12112Orientation.signs box12112_31_gram177_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram177_left := by decide +kernel

private def box12112_31_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram177_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram177_right : Option (Grid 12) := box12112_31_gram177_rightRows.map Grid.ofRows
private theorem box12112_31_gram177_right_eq : splitChild? row12112Orientation.signs box12112_31_gram177_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram177_right := by decide +kernel

private def box12112_31_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram177_left.bind (run row12112Orientation.signs 8 0x84919172813271329286728381638632))).map Grid.toRows)
private def box12112_31_gram178_run0 : Option (Grid 12) := box12112_31_gram178_run0Rows.map Grid.ofRows
private theorem box12112_31_gram178_run0_eq : (box12112_31_gram177_left.bind (run row12112Orientation.signs 8 0x84919172813271329286728381638632)) = box12112_31_gram178_run0 := by decide +kernel

private theorem box12112_31_gram178_run : box12112_31_gram177_left.bind (run row12112Orientation.signs 8 0x84919172813271329286728381638632) = box12112_31_gram178_run0 :=
  box12112_31_gram178_run0_eq

private def box12112_31_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram178_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram178_left : Option (Grid 12) := box12112_31_gram178_leftRows.map Grid.ofRows
private theorem box12112_31_gram178_left_eq : splitChild? row12112Orientation.signs box12112_31_gram178_run0 0 0 2 3 (48142616650169) false = box12112_31_gram178_left := by decide +kernel

private def box12112_31_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram178_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram178_right : Option (Grid 12) := box12112_31_gram178_rightRows.map Grid.ofRows
private theorem box12112_31_gram178_right_eq : splitChild? row12112Orientation.signs box12112_31_gram178_run0 0 0 2 3 (48142616650169) true = box12112_31_gram178_right := by decide +kernel

private def box12112_31_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram178_left.bind (run row12112Orientation.signs 21 0x986292718641849064807132849140819071728391838063936290628632813261327032603292712130))).map Grid.toRows)
private def box12112_31_gram179_run0 : Option (Grid 12) := box12112_31_gram179_run0Rows.map Grid.ofRows
private theorem box12112_31_gram179_run0_eq : (box12112_31_gram178_left.bind (run row12112Orientation.signs 21 0x986292718641849064807132849140819071728391838063936290628632813261327032603292712130)) = box12112_31_gram179_run0 := by decide +kernel

private theorem box12112_31_gram179_run : box12112_31_gram178_left.bind (run row12112Orientation.signs 21 0x986292718641849064807132849140819071728391838063936290628632813261327032603292712130) = box12112_31_gram179_run0 :=
  box12112_31_gram179_run0_eq

def box12112_31_gram179 : Tree 12 := .close 21 0x986292718641849064807132849140819071728391838063936290628632813261327032603292712130
private theorem box12112_31_gram179_checked : box12112_31_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram178_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram179_run (by decide +kernel)

private def box12112_31_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram178_right.bind (run row12112Orientation.signs 18 0x819661946483869284914391927181969286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_31_gram180_run0 : Option (Grid 12) := box12112_31_gram180_run0Rows.map Grid.ofRows
private theorem box12112_31_gram180_run0_eq : (box12112_31_gram178_right.bind (run row12112Orientation.signs 18 0x819661946483869284914391927181969286728391839362863281327132613292712130)) = box12112_31_gram180_run0 := by decide +kernel

private theorem box12112_31_gram180_run : box12112_31_gram178_right.bind (run row12112Orientation.signs 18 0x819661946483869284914391927181969286728391839362863281327132613292712130) = box12112_31_gram180_run0 :=
  box12112_31_gram180_run0_eq

def box12112_31_gram180 : Tree 12 := .close 18 0x819661946483869284914391927181969286728391839362863281327132613292712130
private theorem box12112_31_gram180_checked : box12112_31_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram178_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram180_run (by decide +kernel)

def box12112_31_gram178 : Tree 12 := .split 8 0x84919172813271329286728381638632 2 3 (48142616650169) box12112_31_gram179 box12112_31_gram180
private theorem box12112_31_gram178_checked : box12112_31_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram177_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram178_run box12112_31_gram178_left_eq box12112_31_gram178_right_eq box12112_31_gram179_checked box12112_31_gram180_checked

private def box12112_31_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram177_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b832b263b372b263b372a194b2639182b372653251329286b276b16576837283538286328132))).map Grid.toRows)
private def box12112_31_gram181_run0 : Option (Grid 12) := box12112_31_gram181_run0Rows.map Grid.ofRows
private theorem box12112_31_gram181_run0_eq : (box12112_31_gram177_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b832b263b372b263b372a194b2639182b372653251329286b276b16576837283538286328132)) = box12112_31_gram181_run0 := by decide +kernel

private theorem box12112_31_gram181_run : box12112_31_gram177_right.bind (run row12112Orientation.signs 26 0xa8b5b873b563b263b372b263b372b832b263b372b263b372a194b2639182b372653251329286b276b16576837283538286328132) = box12112_31_gram181_run0 :=
  box12112_31_gram181_run0_eq

private def box12112_31_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram181_run0 0 0 2 3 (48142616650169) false).map Grid.toRows)
private def box12112_31_gram181_left : Option (Grid 12) := box12112_31_gram181_leftRows.map Grid.ofRows
private theorem box12112_31_gram181_left_eq : splitChild? row12112Orientation.signs box12112_31_gram181_run0 0 0 2 3 (48142616650169) false = box12112_31_gram181_left := by decide +kernel

private def box12112_31_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram181_run0 0 0 2 3 (48142616650169) true).map Grid.toRows)
private def box12112_31_gram181_right : Option (Grid 12) := box12112_31_gram181_rightRows.map Grid.ofRows
private theorem box12112_31_gram181_right_eq : splitChild? row12112Orientation.signs box12112_31_gram181_run0 0 0 2 3 (48142616650169) true = box12112_31_gram181_right := by decide +kernel

private def box12112_31_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram181_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130))).map Grid.toRows)
private def box12112_31_gram182_run0 : Option (Grid 12) := box12112_31_gram182_run0Rows.map Grid.ofRows
private theorem box12112_31_gram182_run0_eq : (box12112_31_gram181_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130)) = box12112_31_gram182_run0 := by decide +kernel

private theorem box12112_31_gram182_run : box12112_31_gram181_left.bind (run row12112Orientation.signs 10 0xb1a5a194b5635382918251826532b13281322130) = box12112_31_gram182_run0 :=
  box12112_31_gram182_run0_eq

def box12112_31_gram182 : Tree 12 := .close 10 0xb1a5a194b5635382918251826532b13281322130
private theorem box12112_31_gram182_checked : box12112_31_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram182_run (by decide +kernel)

private def box12112_31_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram181_right.bind (run row12112Orientation.signs 14 0xb1a5a194b5635382a18291825182b3726532b13281325132a2512130))).map Grid.toRows)
private def box12112_31_gram183_run0 : Option (Grid 12) := box12112_31_gram183_run0Rows.map Grid.ofRows
private theorem box12112_31_gram183_run0_eq : (box12112_31_gram181_right.bind (run row12112Orientation.signs 14 0xb1a5a194b5635382a18291825182b3726532b13281325132a2512130)) = box12112_31_gram183_run0 := by decide +kernel

private theorem box12112_31_gram183_run : box12112_31_gram181_right.bind (run row12112Orientation.signs 14 0xb1a5a194b5635382a18291825182b3726532b13281325132a2512130) = box12112_31_gram183_run0 :=
  box12112_31_gram183_run0_eq

def box12112_31_gram183 : Tree 12 := .close 14 0xb1a5a194b5635382a18291825182b3726532b13281325132a2512130
private theorem box12112_31_gram183_checked : box12112_31_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram181_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram183_run (by decide +kernel)

def box12112_31_gram181 : Tree 12 := .split 26 0xa8b5b873b563b263b372b263b372b832b263b372b263b372a194b2639182b372653251329286b276b16576837283538286328132 2 3 (48142616650169) box12112_31_gram182 box12112_31_gram183
private theorem box12112_31_gram181_checked : box12112_31_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram177_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram181_run box12112_31_gram181_left_eq box12112_31_gram181_right_eq box12112_31_gram182_checked box12112_31_gram183_checked

def box12112_31_gram177 : Tree 12 := .split 6 0x867381638652763265326132 2 8 (-129858983812954) box12112_31_gram178 box12112_31_gram181
private theorem box12112_31_gram177_checked : box12112_31_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram177_run box12112_31_gram177_left_eq box12112_31_gram177_right_eq box12112_31_gram178_checked box12112_31_gram181_checked

def box12112_31_gram173 : Tree 12 := .split 2 0x72832130 3 6 (-36345323343147) box12112_31_gram174 box12112_31_gram177
private theorem box12112_31_gram173_checked : box12112_31_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram161_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram173_run box12112_31_gram173_left_eq box12112_31_gram173_right_eq box12112_31_gram174_checked box12112_31_gram177_checked

def box12112_31_gram161 : Tree 12 := .split 0 0x0 2 3 (42237112476109) box12112_31_gram162 box12112_31_gram173
theorem box12112_31_gram161_checked : box12112_31_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram161_run box12112_31_gram161_left_eq box12112_31_gram161_right_eq box12112_31_gram162_checked box12112_31_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
