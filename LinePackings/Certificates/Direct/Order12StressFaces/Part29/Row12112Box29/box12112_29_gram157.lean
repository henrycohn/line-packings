module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_29_gram157_run : box12112_29_gram119_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram119_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram119_right

private def box12112_29_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram119_right 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram157_left : Option (Grid 12) := box12112_29_gram157_leftRows.map Grid.ofRows
private theorem box12112_29_gram157_left_eq : splitChild? row12112Orientation.signs box12112_29_gram119_right 0 0 2 3 (41425312911852) false = box12112_29_gram157_left := by decide +kernel

private def box12112_29_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram119_right 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram157_right : Option (Grid 12) := box12112_29_gram157_rightRows.map Grid.ofRows
private theorem box12112_29_gram157_right_eq : splitChild? row12112Orientation.signs box12112_29_gram119_right 0 0 2 3 (41425312911852) true = box12112_29_gram157_right := by decide +kernel

private def box12112_29_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram157_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130))).map Grid.toRows)
private def box12112_29_gram158_run0 : Option (Grid 12) := box12112_29_gram158_run0Rows.map Grid.ofRows
private theorem box12112_29_gram158_run0_eq : (box12112_29_gram157_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130)) = box12112_29_gram158_run0 := by decide +kernel

private theorem box12112_29_gram158_run : box12112_29_gram157_left.bind (run row12112Orientation.signs 7 0x8163863242107283865265322130) = box12112_29_gram158_run0 :=
  box12112_29_gram158_run0_eq

private def box12112_29_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram158_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram158_left : Option (Grid 12) := box12112_29_gram158_leftRows.map Grid.ofRows
private theorem box12112_29_gram158_left_eq : splitChild? row12112Orientation.signs box12112_29_gram158_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram158_left := by decide +kernel

private def box12112_29_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram158_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram158_right : Option (Grid 12) := box12112_29_gram158_rightRows.map Grid.ofRows
private theorem box12112_29_gram158_right_eq : splitChild? row12112Orientation.signs box12112_29_gram158_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram158_right := by decide +kernel

private def box12112_29_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram158_left.bind (run row12112Orientation.signs 7 0xb263b372b276b165768386326132))).map Grid.toRows)
private def box12112_29_gram159_run0 : Option (Grid 12) := box12112_29_gram159_run0Rows.map Grid.ofRows
private theorem box12112_29_gram159_run0_eq : (box12112_29_gram158_left.bind (run row12112Orientation.signs 7 0xb263b372b276b165768386326132)) = box12112_29_gram159_run0 := by decide +kernel

private theorem box12112_29_gram159_run : box12112_29_gram158_left.bind (run row12112Orientation.signs 7 0xb263b372b276b165768386326132) = box12112_29_gram159_run0 :=
  box12112_29_gram159_run0_eq

private def box12112_29_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram159_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram159_left : Option (Grid 12) := box12112_29_gram159_leftRows.map Grid.ofRows
private theorem box12112_29_gram159_left_eq : splitChild? row12112Orientation.signs box12112_29_gram159_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram159_left := by decide +kernel

private def box12112_29_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram159_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram159_right : Option (Grid 12) := box12112_29_gram159_rightRows.map Grid.ofRows
private theorem box12112_29_gram159_right_eq : splitChild? row12112Orientation.signs box12112_29_gram159_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram159_right := by decide +kernel

private def box12112_29_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram159_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37292867283b2635382b3728632))).map Grid.toRows)
private def box12112_29_gram160_run0 : Option (Grid 12) := box12112_29_gram160_run0Rows.map Grid.ofRows
private theorem box12112_29_gram160_run0_eq : (box12112_29_gram159_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37292867283b2635382b3728632)) = box12112_29_gram160_run0 := by decide +kernel

private theorem box12112_29_gram160_run : box12112_29_gram159_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b37292867283b2635382b3728632) = box12112_29_gram160_run0 :=
  box12112_29_gram160_run0_eq

private def box12112_29_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram160_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram160_left : Option (Grid 12) := box12112_29_gram160_leftRows.map Grid.ofRows
private theorem box12112_29_gram160_left_eq : splitChild? row12112Orientation.signs box12112_29_gram160_run0 0 0 2 3 (35376218787846) false = box12112_29_gram160_left := by decide +kernel

private def box12112_29_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram160_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram160_right : Option (Grid 12) := box12112_29_gram160_rightRows.map Grid.ofRows
private theorem box12112_29_gram160_right_eq : splitChild? row12112Orientation.signs box12112_29_gram160_run0 0 0 2 3 (35376218787846) true = box12112_29_gram160_right := by decide +kernel

private def box12112_29_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram160_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b2635382b372863281322130))).map Grid.toRows)
private def box12112_29_gram161_run0 : Option (Grid 12) := box12112_29_gram161_run0Rows.map Grid.ofRows
private theorem box12112_29_gram161_run0_eq : (box12112_29_gram160_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b2635382b372863281322130)) = box12112_29_gram161_run0 := by decide +kernel

private theorem box12112_29_gram161_run : box12112_29_gram160_left.bind (run row12112Orientation.signs 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b2635382b372863281322130) = box12112_29_gram161_run0 :=
  box12112_29_gram161_run0_eq

def box12112_29_gram161 : Tree 12 := .close 27 0x51baa1b8a187a8b5a7b5b1a5a194b873b5635163b3729172b832b53275326532b1327132513292867283b2635382b372863281322130
private theorem box12112_29_gram161_checked : box12112_29_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram160_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram161_run (by decide +kernel)

private def box12112_29_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram160_right.bind (run row12112Orientation.signs 21 0xb273b263b37272b1b271b321b1a5a1947283b563b26353829182b372b5326532b1328132713251322130))).map Grid.toRows)
private def box12112_29_gram162_run0 : Option (Grid 12) := box12112_29_gram162_run0Rows.map Grid.ofRows
private theorem box12112_29_gram162_run0_eq : (box12112_29_gram160_right.bind (run row12112Orientation.signs 21 0xb273b263b37272b1b271b321b1a5a1947283b563b26353829182b372b5326532b1328132713251322130)) = box12112_29_gram162_run0 := by decide +kernel

private theorem box12112_29_gram162_run : box12112_29_gram160_right.bind (run row12112Orientation.signs 21 0xb273b263b37272b1b271b321b1a5a1947283b563b26353829182b372b5326532b1328132713251322130) = box12112_29_gram162_run0 :=
  box12112_29_gram162_run0_eq

def box12112_29_gram162 : Tree 12 := .close 21 0xb273b263b37272b1b271b321b1a5a1947283b563b26353829182b372b5326532b1328132713251322130
private theorem box12112_29_gram162_checked : box12112_29_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram162_run (by decide +kernel)

def box12112_29_gram160 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b37292867283b2635382b3728632 2 3 (35376218787846) box12112_29_gram161 box12112_29_gram162
private theorem box12112_29_gram160_checked : box12112_29_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram159_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram160_run box12112_29_gram160_left_eq box12112_29_gram160_right_eq box12112_29_gram161_checked box12112_29_gram162_checked

private def box12112_29_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram159_right.bind (run row12112Orientation.signs 32 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b43242514031431054ba9183b263b3729362b532b432403143104298b2639263b37240319283b2635163b372936265325132438192867283b2635382b37286328132))).map Grid.toRows)
private def box12112_29_gram163_run0 : Option (Grid 12) := box12112_29_gram163_run0Rows.map Grid.ofRows
private theorem box12112_29_gram163_run0_eq : (box12112_29_gram159_right.bind (run row12112Orientation.signs 32 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b43242514031431054ba9183b263b3729362b532b432403143104298b2639263b37240319283b2635163b372936265325132438192867283b2635382b37286328132)) = box12112_29_gram163_run0 := by decide +kernel

private def box12112_29_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram163_run0.bind (run row12112Orientation.signs 21 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b432))).map Grid.toRows)
private def box12112_29_gram163_run32 : Option (Grid 12) := box12112_29_gram163_run32Rows.map Grid.ofRows
private theorem box12112_29_gram163_run32_eq : (box12112_29_gram163_run0.bind (run row12112Orientation.signs 21 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b432)) = box12112_29_gram163_run32 := by decide +kernel

private theorem box12112_29_gram163_run : box12112_29_gram159_right.bind (run row12112Orientation.signs 53 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b43242514031431054ba9183b263b3729362b532b432403143104298b2639263b37240319283b2635163b372936265325132438192867283b2635382b37286328132) = box12112_29_gram163_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b43242514031431054ba9183b263b3729362b532b432403143104298b2639263b37240319283b2635163b372936265325132438192867283b2635382b37286328132 box12112_29_gram163_run0_eq (box12112_29_gram163_run32_eq)

def box12112_29_gram163 : Tree 12 := .close 53 0x614343b2b372b342b43243614231432142966194b263645343b2b3724251431054ba42966453b532b43242514031431054ba9183b263b3729362b532b432403143104298b2639263b37240319283b2635163b372936265325132438192867283b2635382b37286328132
private theorem box12112_29_gram163_checked : box12112_29_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram159_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram163_run (by decide +kernel)

def box12112_29_gram159 : Tree 12 := .split 7 0xb263b372b276b165768386326132 2 8 (-129484644513937) box12112_29_gram160 box12112_29_gram163
private theorem box12112_29_gram159_checked : box12112_29_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram158_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram159_run box12112_29_gram159_left_eq box12112_29_gram159_right_eq box12112_29_gram160_checked box12112_29_gram163_checked

private def box12112_29_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram158_right.bind (run row12112Orientation.signs 4 0xb276b16576838632))).map Grid.toRows)
private def box12112_29_gram164_run0 : Option (Grid 12) := box12112_29_gram164_run0Rows.map Grid.ofRows
private theorem box12112_29_gram164_run0_eq : (box12112_29_gram158_right.bind (run row12112Orientation.signs 4 0xb276b16576838632)) = box12112_29_gram164_run0 := by decide +kernel

private theorem box12112_29_gram164_run : box12112_29_gram158_right.bind (run row12112Orientation.signs 4 0xb276b16576838632) = box12112_29_gram164_run0 :=
  box12112_29_gram164_run0_eq

private def box12112_29_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram164_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram164_left : Option (Grid 12) := box12112_29_gram164_leftRows.map Grid.ofRows
private theorem box12112_29_gram164_left_eq : splitChild? row12112Orientation.signs box12112_29_gram164_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram164_left := by decide +kernel

private def box12112_29_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram164_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram164_right : Option (Grid 12) := box12112_29_gram164_rightRows.map Grid.ofRows
private theorem box12112_29_gram164_right_eq : splitChild? row12112Orientation.signs box12112_29_gram164_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram164_right := by decide +kernel

private def box12112_29_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram164_left.bind (run row12112Orientation.signs 15 0xa285a8b5b832b532b873b263b372b263b37292867283b2635382b3728632))).map Grid.toRows)
private def box12112_29_gram165_run0 : Option (Grid 12) := box12112_29_gram165_run0Rows.map Grid.ofRows
private theorem box12112_29_gram165_run0_eq : (box12112_29_gram164_left.bind (run row12112Orientation.signs 15 0xa285a8b5b832b532b873b263b372b263b37292867283b2635382b3728632)) = box12112_29_gram165_run0 := by decide +kernel

private theorem box12112_29_gram165_run : box12112_29_gram164_left.bind (run row12112Orientation.signs 15 0xa285a8b5b832b532b873b263b372b263b37292867283b2635382b3728632) = box12112_29_gram165_run0 :=
  box12112_29_gram165_run0_eq

private def box12112_29_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram165_run0 0 0 2 3 (35376218787846) false).map Grid.toRows)
private def box12112_29_gram165_left : Option (Grid 12) := box12112_29_gram165_leftRows.map Grid.ofRows
private theorem box12112_29_gram165_left_eq : splitChild? row12112Orientation.signs box12112_29_gram165_run0 0 0 2 3 (35376218787846) false = box12112_29_gram165_left := by decide +kernel

private def box12112_29_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram165_run0 0 0 2 3 (35376218787846) true).map Grid.toRows)
private def box12112_29_gram165_right : Option (Grid 12) := box12112_29_gram165_rightRows.map Grid.ofRows
private theorem box12112_29_gram165_right_eq : splitChild? row12112Orientation.signs box12112_29_gram165_run0 0 0 2 3 (35376218787846) true = box12112_29_gram165_right := by decide +kernel

private def box12112_29_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram165_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327132b26381635382813261322130))).map Grid.toRows)
private def box12112_29_gram166_run0 : Option (Grid 12) := box12112_29_gram166_run0Rows.map Grid.ofRows
private theorem box12112_29_gram166_run0_eq : (box12112_29_gram165_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327132b26381635382813261322130)) = box12112_29_gram166_run0 := by decide +kernel

private theorem box12112_29_gram166_run : box12112_29_gram165_left.bind (run row12112Orientation.signs 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327132b26381635382813261322130) = box12112_29_gram166_run0 :=
  box12112_29_gram166_run0_eq

def box12112_29_gram166 : Tree 12 := .close 20 0x51baa1b8a187a8b5a7b5b873b5635163b372b83275326532b1327132b26381635382813261322130
private theorem box12112_29_gram166_checked : box12112_29_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram165_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram166_run (by decide +kernel)

private def box12112_29_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram165_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a194b873b5639182b372a1526532b132813251322130))).map Grid.toRows)
private def box12112_29_gram167_run0 : Option (Grid 12) := box12112_29_gram167_run0Rows.map Grid.ofRows
private theorem box12112_29_gram167_run0_eq : (box12112_29_gram165_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a194b873b5639182b372a1526532b132813251322130)) = box12112_29_gram167_run0 := by decide +kernel

private theorem box12112_29_gram167_run : box12112_29_gram165_right.bind (run row12112Orientation.signs 15 0x51baa1b8a8b5b1a5a194b873b5639182b372a1526532b132813251322130) = box12112_29_gram167_run0 :=
  box12112_29_gram167_run0_eq

def box12112_29_gram167 : Tree 12 := .close 15 0x51baa1b8a8b5b1a5a194b873b5639182b372a1526532b132813251322130
private theorem box12112_29_gram167_checked : box12112_29_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram165_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram167_run (by decide +kernel)

def box12112_29_gram165 : Tree 12 := .split 15 0xa285a8b5b832b532b873b263b372b263b37292867283b2635382b3728632 2 3 (35376218787846) box12112_29_gram166 box12112_29_gram167
private theorem box12112_29_gram165_checked : box12112_29_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram164_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram165_run box12112_29_gram165_left_eq box12112_29_gram165_right_eq box12112_29_gram166_checked box12112_29_gram167_checked

private def box12112_29_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram164_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b45343b2a182b372b1324251431054baa8b5a265b873b263b372b832b532b43240314310b263b3724031b263b372653251324381429892867283b2635382b37286328132))).map Grid.toRows)
private def box12112_29_gram168_run0 : Option (Grid 12) := box12112_29_gram168_run0Rows.map Grid.ofRows
private theorem box12112_29_gram168_run0_eq : (box12112_29_gram164_right.bind (run row12112Orientation.signs 32 0x51baa1b8b1a4b45343b2a182b372b1324251431054baa8b5a265b873b263b372b832b532b43240314310b263b3724031b263b372653251324381429892867283b2635382b37286328132)) = box12112_29_gram168_run0 := by decide +kernel

private def box12112_29_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram168_run0.bind (run row12112Orientation.signs 5 0x51baa1b8b1a4b45343b2))).map Grid.toRows)
private def box12112_29_gram168_run32 : Option (Grid 12) := box12112_29_gram168_run32Rows.map Grid.ofRows
private theorem box12112_29_gram168_run32_eq : (box12112_29_gram168_run0.bind (run row12112Orientation.signs 5 0x51baa1b8b1a4b45343b2)) = box12112_29_gram168_run32 := by decide +kernel

private theorem box12112_29_gram168_run : box12112_29_gram164_right.bind (run row12112Orientation.signs 37 0x51baa1b8b1a4b45343b2a182b372b1324251431054baa8b5a265b873b263b372b832b532b43240314310b263b3724031b263b372653251324381429892867283b2635382b37286328132) = box12112_29_gram168_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8b1a4b45343b2a182b372b1324251431054baa8b5a265b873b263b372b832b532b43240314310b263b3724031b263b372653251324381429892867283b2635382b37286328132 box12112_29_gram168_run0_eq (box12112_29_gram168_run32_eq)

def box12112_29_gram168 : Tree 12 := .close 37 0x51baa1b8b1a4b45343b2a182b372b1324251431054baa8b5a265b873b263b372b832b532b43240314310b263b3724031b263b372653251324381429892867283b2635382b37286328132
private theorem box12112_29_gram168_checked : box12112_29_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram164_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram168_run (by decide +kernel)

def box12112_29_gram164 : Tree 12 := .split 4 0xb276b16576838632 2 8 (-129484644513937) box12112_29_gram165 box12112_29_gram168
private theorem box12112_29_gram164_checked : box12112_29_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram158_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram164_run box12112_29_gram164_left_eq box12112_29_gram164_right_eq box12112_29_gram165_checked box12112_29_gram168_checked

def box12112_29_gram158 : Tree 12 := .split 7 0x8163863242107283865265322130 3 6 (-37352136240708) box12112_29_gram159 box12112_29_gram164
private theorem box12112_29_gram158_checked : box12112_29_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram157_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram158_run box12112_29_gram158_left_eq box12112_29_gram158_right_eq box12112_29_gram159_checked box12112_29_gram164_checked

private def box12112_29_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram157_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_29_gram169_run0 : Option (Grid 12) := box12112_29_gram169_run0Rows.map Grid.ofRows
private theorem box12112_29_gram169_run0_eq : (box12112_29_gram157_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_29_gram169_run0 := by decide +kernel

private theorem box12112_29_gram169_run : box12112_29_gram157_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_29_gram169_run0 :=
  box12112_29_gram169_run0_eq

private def box12112_29_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram169_run0 0 0 3 6 (-37352136240708) false).map Grid.toRows)
private def box12112_29_gram169_left : Option (Grid 12) := box12112_29_gram169_leftRows.map Grid.ofRows
private theorem box12112_29_gram169_left_eq : splitChild? row12112Orientation.signs box12112_29_gram169_run0 0 0 3 6 (-37352136240708) false = box12112_29_gram169_left := by decide +kernel

private def box12112_29_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram169_run0 0 0 3 6 (-37352136240708) true).map Grid.toRows)
private def box12112_29_gram169_right : Option (Grid 12) := box12112_29_gram169_rightRows.map Grid.ofRows
private theorem box12112_29_gram169_right_eq : splitChild? row12112Orientation.signs box12112_29_gram169_run0 0 0 3 6 (-37352136240708) true = box12112_29_gram169_right := by decide +kernel

private def box12112_29_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram169_left.bind (run row12112Orientation.signs 5 0x81638673863261326032))).map Grid.toRows)
private def box12112_29_gram170_run0 : Option (Grid 12) := box12112_29_gram170_run0Rows.map Grid.ofRows
private theorem box12112_29_gram170_run0_eq : (box12112_29_gram169_left.bind (run row12112Orientation.signs 5 0x81638673863261326032)) = box12112_29_gram170_run0 := by decide +kernel

private theorem box12112_29_gram170_run : box12112_29_gram169_left.bind (run row12112Orientation.signs 5 0x81638673863261326032) = box12112_29_gram170_run0 :=
  box12112_29_gram170_run0_eq

private def box12112_29_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram170_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram170_left : Option (Grid 12) := box12112_29_gram170_leftRows.map Grid.ofRows
private theorem box12112_29_gram170_left_eq : splitChild? row12112Orientation.signs box12112_29_gram170_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram170_left := by decide +kernel

private def box12112_29_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram170_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram170_right : Option (Grid 12) := box12112_29_gram170_rightRows.map Grid.ofRows
private theorem box12112_29_gram170_right_eq : splitChild? row12112Orientation.signs box12112_29_gram170_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram170_right := by decide +kernel

private def box12112_29_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram170_left.bind (run row12112Orientation.signs 29 0x98628641849064806198819690868063869284914081907181969286926386929362849192719172713290327032927192867283816386328132))).map Grid.toRows)
private def box12112_29_gram171_run0 : Option (Grid 12) := box12112_29_gram171_run0Rows.map Grid.ofRows
private theorem box12112_29_gram171_run0_eq : (box12112_29_gram170_left.bind (run row12112Orientation.signs 29 0x98628641849064806198819690868063869284914081907181969286926386929362849192719172713290327032927192867283816386328132)) = box12112_29_gram171_run0 := by decide +kernel

private theorem box12112_29_gram171_run : box12112_29_gram170_left.bind (run row12112Orientation.signs 29 0x98628641849064806198819690868063869284914081907181969286926386929362849192719172713290327032927192867283816386328132) = box12112_29_gram171_run0 :=
  box12112_29_gram171_run0_eq

def box12112_29_gram171 : Tree 12 := .close 29 0x98628641849064806198819690868063869284914081907181969286926386929362849192719172713290327032927192867283816386328132
private theorem box12112_29_gram171_checked : box12112_29_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram170_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram171_run (by decide +kernel)

private def box12112_29_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram170_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372a251a194b263b3729172713251329286b276b16576837283538286328132))).map Grid.toRows)
private def box12112_29_gram172_run0 : Option (Grid 12) := box12112_29_gram172_run0Rows.map Grid.ofRows
private theorem box12112_29_gram172_run0_eq : (box12112_29_gram170_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372a251a194b263b3729172713251329286b276b16576837283538286328132)) = box12112_29_gram172_run0 := by decide +kernel

private theorem box12112_29_gram172_run : box12112_29_gram170_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372a251a194b263b3729172713251329286b276b16576837283538286328132) = box12112_29_gram172_run0 :=
  box12112_29_gram172_run0_eq

private def box12112_29_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram172_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram172_left : Option (Grid 12) := box12112_29_gram172_leftRows.map Grid.ofRows
private theorem box12112_29_gram172_left_eq : splitChild? row12112Orientation.signs box12112_29_gram172_run0 0 0 2 3 (47474407035858) false = box12112_29_gram172_left := by decide +kernel

private def box12112_29_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram172_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram172_right : Option (Grid 12) := box12112_29_gram172_rightRows.map Grid.ofRows
private theorem box12112_29_gram172_right_eq : splitChild? row12112Orientation.signs box12112_29_gram172_run0 0 0 2 3 (47474407035858) true = box12112_29_gram172_right := by decide +kernel

private def box12112_29_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram172_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b263a98253825182b37265328132713251329271a8212130))).map Grid.toRows)
private def box12112_29_gram173_run0 : Option (Grid 12) := box12112_29_gram173_run0Rows.map Grid.ofRows
private theorem box12112_29_gram173_run0_eq : (box12112_29_gram172_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b263a98253825182b37265328132713251329271a8212130)) = box12112_29_gram173_run0 := by decide +kernel

private theorem box12112_29_gram173_run : box12112_29_gram172_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a1947283b563b263a98253825182b37265328132713251329271a8212130) = box12112_29_gram173_run0 :=
  box12112_29_gram173_run0_eq

def box12112_29_gram173 : Tree 12 := .close 17 0x21b7b1a5a1947283b563b263a98253825182b37265328132713251329271a8212130
private theorem box12112_29_gram173_checked : box12112_29_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram172_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram173_run (by decide +kernel)

private def box12112_29_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram172_right.bind (run row12112Orientation.signs 29 0xb873b8638692b37272b1b271b3219286b1a5a1947283b563b2639263a98253825182b372936286326532b1328132713251329271a251a8212130))).map Grid.toRows)
private def box12112_29_gram174_run0 : Option (Grid 12) := box12112_29_gram174_run0Rows.map Grid.ofRows
private theorem box12112_29_gram174_run0_eq : (box12112_29_gram172_right.bind (run row12112Orientation.signs 29 0xb873b8638692b37272b1b271b3219286b1a5a1947283b563b2639263a98253825182b372936286326532b1328132713251329271a251a8212130)) = box12112_29_gram174_run0 := by decide +kernel

private theorem box12112_29_gram174_run : box12112_29_gram172_right.bind (run row12112Orientation.signs 29 0xb873b8638692b37272b1b271b3219286b1a5a1947283b563b2639263a98253825182b372936286326532b1328132713251329271a251a8212130) = box12112_29_gram174_run0 :=
  box12112_29_gram174_run0_eq

def box12112_29_gram174 : Tree 12 := .close 29 0xb873b8638692b37272b1b271b3219286b1a5a1947283b563b2639263a98253825182b372936286326532b1328132713251329271a251a8212130
private theorem box12112_29_gram174_checked : box12112_29_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram174_run (by decide +kernel)

def box12112_29_gram172 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372a251a194b263b3729172713251329286b276b16576837283538286328132 2 3 (47474407035858) box12112_29_gram173 box12112_29_gram174
private theorem box12112_29_gram172_checked : box12112_29_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram172_run box12112_29_gram172_left_eq box12112_29_gram172_right_eq box12112_29_gram173_checked box12112_29_gram174_checked

def box12112_29_gram170 : Tree 12 := .split 5 0x81638673863261326032 2 8 (-129484644513937) box12112_29_gram171 box12112_29_gram172
private theorem box12112_29_gram170_checked : box12112_29_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram170_run box12112_29_gram170_left_eq box12112_29_gram170_right_eq box12112_29_gram171_checked box12112_29_gram172_checked

private def box12112_29_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram169_right.bind (run row12112Orientation.signs 6 0x816386328673763261326032))).map Grid.toRows)
private def box12112_29_gram175_run0 : Option (Grid 12) := box12112_29_gram175_run0Rows.map Grid.ofRows
private theorem box12112_29_gram175_run0_eq : (box12112_29_gram169_right.bind (run row12112Orientation.signs 6 0x816386328673763261326032)) = box12112_29_gram175_run0 := by decide +kernel

private theorem box12112_29_gram175_run : box12112_29_gram169_right.bind (run row12112Orientation.signs 6 0x816386328673763261326032) = box12112_29_gram175_run0 :=
  box12112_29_gram175_run0_eq

private def box12112_29_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram175_run0 0 0 2 8 (-129484644513937) false).map Grid.toRows)
private def box12112_29_gram175_left : Option (Grid 12) := box12112_29_gram175_leftRows.map Grid.ofRows
private theorem box12112_29_gram175_left_eq : splitChild? row12112Orientation.signs box12112_29_gram175_run0 0 0 2 8 (-129484644513937) false = box12112_29_gram175_left := by decide +kernel

private def box12112_29_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram175_run0 0 0 2 8 (-129484644513937) true).map Grid.toRows)
private def box12112_29_gram175_right : Option (Grid 12) := box12112_29_gram175_rightRows.map Grid.ofRows
private theorem box12112_29_gram175_right_eq : splitChild? row12112Orientation.signs box12112_29_gram175_run0 0 0 2 8 (-129484644513937) true = box12112_29_gram175_right := by decide +kernel

private def box12112_29_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram175_left.bind (run row12112Orientation.signs 7 0x8491917271329286728386328132))).map Grid.toRows)
private def box12112_29_gram176_run0 : Option (Grid 12) := box12112_29_gram176_run0Rows.map Grid.ofRows
private theorem box12112_29_gram176_run0_eq : (box12112_29_gram175_left.bind (run row12112Orientation.signs 7 0x8491917271329286728386328132)) = box12112_29_gram176_run0 := by decide +kernel

private theorem box12112_29_gram176_run : box12112_29_gram175_left.bind (run row12112Orientation.signs 7 0x8491917271329286728386328132) = box12112_29_gram176_run0 :=
  box12112_29_gram176_run0_eq

private def box12112_29_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram176_run0 0 0 2 3 (47474407035858) false).map Grid.toRows)
private def box12112_29_gram176_left : Option (Grid 12) := box12112_29_gram176_leftRows.map Grid.ofRows
private theorem box12112_29_gram176_left_eq : splitChild? row12112Orientation.signs box12112_29_gram176_run0 0 0 2 3 (47474407035858) false = box12112_29_gram176_left := by decide +kernel

private def box12112_29_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram176_run0 0 0 2 3 (47474407035858) true).map Grid.toRows)
private def box12112_29_gram176_right : Option (Grid 12) := box12112_29_gram176_rightRows.map Grid.ofRows
private theorem box12112_29_gram176_right_eq : splitChild? row12112Orientation.signs box12112_29_gram176_run0 0 0 2 3 (47474407035858) true = box12112_29_gram176_right := by decide +kernel

private def box12112_29_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram176_left.bind (run row12112Orientation.signs 25 0x9862927186418490648080527132503284914081907170219286538291729062806250628632653281326132603292712130))).map Grid.toRows)
private def box12112_29_gram177_run0 : Option (Grid 12) := box12112_29_gram177_run0Rows.map Grid.ofRows
private theorem box12112_29_gram177_run0_eq : (box12112_29_gram176_left.bind (run row12112Orientation.signs 25 0x9862927186418490648080527132503284914081907170219286538291729062806250628632653281326132603292712130)) = box12112_29_gram177_run0 := by decide +kernel

private theorem box12112_29_gram177_run : box12112_29_gram176_left.bind (run row12112Orientation.signs 25 0x9862927186418490648080527132503284914081907170219286538291729062806250628632653281326132603292712130) = box12112_29_gram177_run0 :=
  box12112_29_gram177_run0_eq

def box12112_29_gram177 : Tree 12 := .close 25 0x9862927186418490648080527132503284914081907170219286538291729062806250628632653281326132603292712130
private theorem box12112_29_gram177_checked : box12112_29_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram177_run (by decide +kernel)

private def box12112_29_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram176_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927181969286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_29_gram178_run0 : Option (Grid 12) := box12112_29_gram178_run0Rows.map Grid.ofRows
private theorem box12112_29_gram178_run0_eq : (box12112_29_gram176_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927181969286728391839362863281327132613292712130)) = box12112_29_gram178_run0 := by decide +kernel

private theorem box12112_29_gram178_run : box12112_29_gram176_right.bind (run row12112Orientation.signs 17 0x61846483869284914391927181969286728391839362863281327132613292712130) = box12112_29_gram178_run0 :=
  box12112_29_gram178_run0_eq

def box12112_29_gram178 : Tree 12 := .close 17 0x61846483869284914391927181969286728391839362863281327132613292712130
private theorem box12112_29_gram178_checked : box12112_29_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram178_run (by decide +kernel)

def box12112_29_gram176 : Tree 12 := .split 7 0x8491917271329286728386328132 2 3 (47474407035858) box12112_29_gram177 box12112_29_gram178
private theorem box12112_29_gram176_checked : box12112_29_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram176_run box12112_29_gram176_left_eq box12112_29_gram176_right_eq box12112_29_gram177_checked box12112_29_gram178_checked

private def box12112_29_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram175_right.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5b873b563b263b372b832b263b063b372b263b372a251a1948073b2639182b372a052653271325132703250329286b276b1657683728350635382508286328132))).map Grid.toRows)
private def box12112_29_gram179_run0 : Option (Grid 12) := box12112_29_gram179_run0Rows.map Grid.ofRows
private theorem box12112_29_gram179_run0_eq : (box12112_29_gram175_right.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5b873b563b263b372b832b263b063b372b263b372a251a1948073b2639182b372a052653271325132703250329286b276b1657683728350635382508286328132)) = box12112_29_gram179_run0 := by decide +kernel

private def box12112_29_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram179_run0.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5))).map Grid.toRows)
private def box12112_29_gram179_run32 : Option (Grid 12) := box12112_29_gram179_run32Rows.map Grid.ofRows
private theorem box12112_29_gram179_run32_eq : (box12112_29_gram179_run0.bind (run row12112Orientation.signs 32 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5)) = box12112_29_gram179_run32 := by decide +kernel

private def box12112_29_gram179_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram179_run32.bind (run row12112Orientation.signs 18 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8))).map Grid.toRows)
private def box12112_29_gram179_run64 : Option (Grid 12) := box12112_29_gram179_run64Rows.map Grid.ofRows
private theorem box12112_29_gram179_run64_eq : (box12112_29_gram179_run32.bind (run row12112Orientation.signs 18 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8)) = box12112_29_gram179_run64 := by decide +kernel

private theorem box12112_29_gram179_run : box12112_29_gram175_right.bind (run row12112Orientation.signs 82 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5b873b563b263b372b832b263b063b372b263b372a251a1948073b2639182b372a052653271325132703250329286b276b1657683728350635382508286328132) = box12112_29_gram179_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5b873b563b263b372b832b263b063b372b263b372a251a1948073b2639182b372a052653271325132703250329286b276b1657683728350635382508286328132 box12112_29_gram179_run0_eq (run_from_eq row12112Orientation.signs 32 18 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5 box12112_29_gram179_run32_eq (box12112_29_gram179_run64_eq))

def box12112_29_gram179 : Tree 12 := .close 82 0xb1a2b172a1527132a2b172b1b271a251a15051ba21b7b1a5a182a251a051a15051baa0b8a8b5b1a5a285b873b563a182b372b132b032a251a05151baa8b5b1a5a285b873b563b263a182b372b832b132a251a8b5a285b873b563b263a182b372b832a8b5b873b563b263b372b832b263b063b372b263b372a251a1948073b2639182b372a052653271325132703250329286b276b1657683728350635382508286328132
private theorem box12112_29_gram179_checked : box12112_29_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram179_run (by decide +kernel)

def box12112_29_gram175 : Tree 12 := .split 6 0x816386328673763261326032 2 8 (-129484644513937) box12112_29_gram176 box12112_29_gram179
private theorem box12112_29_gram175_checked : box12112_29_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram175_run box12112_29_gram175_left_eq box12112_29_gram175_right_eq box12112_29_gram176_checked box12112_29_gram179_checked

def box12112_29_gram169 : Tree 12 := .split 2 0x72832130 3 6 (-37352136240708) box12112_29_gram170 box12112_29_gram175
private theorem box12112_29_gram169_checked : box12112_29_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram157_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram169_run box12112_29_gram169_left_eq box12112_29_gram169_right_eq box12112_29_gram170_checked box12112_29_gram175_checked

def box12112_29_gram157 : Tree 12 := .split 0 0x0 2 3 (41425312911852) box12112_29_gram158 box12112_29_gram169
theorem box12112_29_gram157_checked : box12112_29_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram157_run box12112_29_gram157_left_eq box12112_29_gram157_right_eq box12112_29_gram158_checked box12112_29_gram169_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
