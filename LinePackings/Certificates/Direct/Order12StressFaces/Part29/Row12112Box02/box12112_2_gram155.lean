module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram133_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130))).map Grid.toRows)
private def box12112_2_gram155_run0 : Option (Grid 12) := box12112_2_gram155_run0Rows.map Grid.ofRows
private theorem box12112_2_gram155_run0_eq : (box12112_2_gram133_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130)) = box12112_2_gram155_run0 := by decide +kernel

private theorem box12112_2_gram155_run : box12112_2_gram133_right.bind (run row12112Orientation.signs 8 0x92715120728350636532513260322130) = box12112_2_gram155_run0 :=
  box12112_2_gram155_run0_eq

private def box12112_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram155_run0 0 0 3 6 (-14002409233223) false).map Grid.toRows)
private def box12112_2_gram155_left : Option (Grid 12) := box12112_2_gram155_leftRows.map Grid.ofRows
private theorem box12112_2_gram155_left_eq : splitChild? row12112Orientation.signs box12112_2_gram155_run0 0 0 3 6 (-14002409233223) false = box12112_2_gram155_left := by decide +kernel

private def box12112_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram155_run0 0 0 3 6 (-14002409233223) true).map Grid.toRows)
private def box12112_2_gram155_right : Option (Grid 12) := box12112_2_gram155_rightRows.map Grid.ofRows
private theorem box12112_2_gram155_right_eq : splitChild? row12112Orientation.signs box12112_2_gram155_run0 0 0 3 6 (-14002409233223) true = box12112_2_gram155_right := by decide +kernel

private def box12112_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram155_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_2_gram156_run0 : Option (Grid 12) := box12112_2_gram156_run0Rows.map Grid.ofRows
private theorem box12112_2_gram156_run0_eq : (box12112_2_gram155_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_2_gram156_run0 := by decide +kernel

private theorem box12112_2_gram156_run : box12112_2_gram155_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_2_gram156_run0 :=
  box12112_2_gram156_run0_eq

private def box12112_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram156_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram156_left : Option (Grid 12) := box12112_2_gram156_leftRows.map Grid.ofRows
private theorem box12112_2_gram156_left_eq : splitChild? row12112Orientation.signs box12112_2_gram156_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram156_left := by decide +kernel

private def box12112_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram156_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram156_right : Option (Grid 12) := box12112_2_gram156_rightRows.map Grid.ofRows
private theorem box12112_2_gram156_right_eq : splitChild? row12112Orientation.signs box12112_2_gram156_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram156_right := by decide +kernel

private def box12112_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram156_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283))).map Grid.toRows)
private def box12112_2_gram157_run0 : Option (Grid 12) := box12112_2_gram157_run0Rows.map Grid.ofRows
private theorem box12112_2_gram157_run0_eq : (box12112_2_gram156_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283)) = box12112_2_gram157_run0 := by decide +kernel

private theorem box12112_2_gram157_run : box12112_2_gram156_left.bind (run row12112Orientation.signs 7 0x7285752172857521728575217283) = box12112_2_gram157_run0 :=
  box12112_2_gram157_run0_eq

private def box12112_2_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram157_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram157_left : Option (Grid 12) := box12112_2_gram157_leftRows.map Grid.ofRows
private theorem box12112_2_gram157_left_eq : splitChild? row12112Orientation.signs box12112_2_gram157_run0 0 0 2 3 (61670800169574) false = box12112_2_gram157_left := by decide +kernel

private def box12112_2_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram157_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram157_right : Option (Grid 12) := box12112_2_gram157_rightRows.map Grid.ofRows
private theorem box12112_2_gram157_right_eq : splitChild? row12112Orientation.signs box12112_2_gram157_run0 0 0 2 3 (61670800169574) true = box12112_2_gram157_right := by decide +kernel

private def box12112_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram157_left.bind (run row12112Orientation.signs 28 0x8296928686329271869082969286728586927132927190717521728572839183718393629062815286327532813251327032603292712130))).map Grid.toRows)
private def box12112_2_gram158_run0 : Option (Grid 12) := box12112_2_gram158_run0Rows.map Grid.ofRows
private theorem box12112_2_gram158_run0_eq : (box12112_2_gram157_left.bind (run row12112Orientation.signs 28 0x8296928686329271869082969286728586927132927190717521728572839183718393629062815286327532813251327032603292712130)) = box12112_2_gram158_run0 := by decide +kernel

private theorem box12112_2_gram158_run : box12112_2_gram157_left.bind (run row12112Orientation.signs 28 0x8296928686329271869082969286728586927132927190717521728572839183718393629062815286327532813251327032603292712130) = box12112_2_gram158_run0 :=
  box12112_2_gram158_run0_eq

def box12112_2_gram158 : Tree 12 := .close 28 0x8296928686329271869082969286728586927132927190717521728572839183718393629062815286327532813251327032603292712130
private theorem box12112_2_gram158_checked : box12112_2_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram157_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram158_run (by decide +kernel)

private def box12112_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram157_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130))).map Grid.toRows)
private def box12112_2_gram159_run0 : Option (Grid 12) := box12112_2_gram159_run0Rows.map Grid.ofRows
private theorem box12112_2_gram159_run0_eq : (box12112_2_gram157_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130)) = box12112_2_gram159_run0 := by decide +kernel

private theorem box12112_2_gram159_run : box12112_2_gram157_right.bind (run row12112Orientation.signs 8 0x92869285869295628632653292712130) = box12112_2_gram159_run0 :=
  box12112_2_gram159_run0_eq

def box12112_2_gram159 : Tree 12 := .close 8 0x92869285869295628632653292712130
private theorem box12112_2_gram159_checked : box12112_2_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram157_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram159_run (by decide +kernel)

def box12112_2_gram157 : Tree 12 := .split 7 0x7285752172857521728575217283 2 3 (61670800169574) box12112_2_gram158 box12112_2_gram159
private theorem box12112_2_gram157_checked : box12112_2_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram156_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram157_run box12112_2_gram157_left_eq box12112_2_gram157_right_eq box12112_2_gram158_checked box12112_2_gram159_checked

private theorem box12112_2_gram160_run : box12112_2_gram156_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram156_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram156_right

private def box12112_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram156_right 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram160_left : Option (Grid 12) := box12112_2_gram160_leftRows.map Grid.ofRows
private theorem box12112_2_gram160_left_eq : splitChild? row12112Orientation.signs box12112_2_gram156_right 0 0 2 3 (61670800169574) false = box12112_2_gram160_left := by decide +kernel

private def box12112_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram156_right 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram160_right : Option (Grid 12) := box12112_2_gram160_rightRows.map Grid.ofRows
private theorem box12112_2_gram160_right_eq : splitChild? row12112Orientation.signs box12112_2_gram156_right 0 0 2 3 (61670800169574) true = box12112_2_gram160_right := by decide +kernel

private def box12112_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram160_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b37271327032b296728372819271902171838132728391839362b16286528152653281326132513292712130))).map Grid.toRows)
private def box12112_2_gram161_run0 : Option (Grid 12) := box12112_2_gram161_run0Rows.map Grid.ofRows
private theorem box12112_2_gram161_run0_eq : (box12112_2_gram160_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b37271327032b296728372819271902171838132728391839362b16286528152653281326132513292712130)) = box12112_2_gram161_run0 := by decide +kernel

private def box12112_2_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram161_run0.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_2_gram161_run32 : Option (Grid 12) := box12112_2_gram161_run32Rows.map Grid.ofRows
private theorem box12112_2_gram161_run32_eq : (box12112_2_gram161_run0.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372)) = box12112_2_gram161_run32 := by decide +kernel

private theorem box12112_2_gram161_run : box12112_2_gram160_left.bind (run row12112Orientation.signs 40 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b37271327032b296728372819271902171838132728391839362b16286528152653281326132513292712130) = box12112_2_gram161_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b37271327032b296728372819271902171838132728391839362b16286528152653281326132513292712130 box12112_2_gram161_run0_eq (box12112_2_gram161_run32_eq)

private def box12112_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram161_run32 0 0 3 6 (-26132656246120) false).map Grid.toRows)
private def box12112_2_gram161_left : Option (Grid 12) := box12112_2_gram161_leftRows.map Grid.ofRows
private theorem box12112_2_gram161_left_eq : splitChild? row12112Orientation.signs box12112_2_gram161_run32 0 0 3 6 (-26132656246120) false = box12112_2_gram161_left := by decide +kernel

private def box12112_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram161_run32 0 0 3 6 (-26132656246120) true).map Grid.toRows)
private def box12112_2_gram161_right : Option (Grid 12) := box12112_2_gram161_rightRows.map Grid.ofRows
private theorem box12112_2_gram161_right_eq : splitChild? row12112Orientation.signs box12112_2_gram161_run32 0 0 3 6 (-26132656246120) true = box12112_2_gram161_right := by decide +kernel

private def box12112_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram161_left.bind (run row12112Orientation.signs 32 0x917691a476b376839183b3729362a1525132a2b1a251b321869053869286b1a590737063a152b132a2b19071a2518690b1a5a19476b391839073b563b2638063b372936286326532b13261326032))).map Grid.toRows)
private def box12112_2_gram162_run0 : Option (Grid 12) := box12112_2_gram162_run0Rows.map Grid.ofRows
private theorem box12112_2_gram162_run0_eq : (box12112_2_gram161_left.bind (run row12112Orientation.signs 32 0x917691a476b376839183b3729362a1525132a2b1a251b321869053869286b1a590737063a152b132a2b19071a2518690b1a5a19476b391839073b563b2638063b372936286326532b13261326032)) = box12112_2_gram162_run0 := by decide +kernel

private def box12112_2_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram162_run0.bind (run row12112Orientation.signs 7 0x917691a476b376839183b3729362))).map Grid.toRows)
private def box12112_2_gram162_run32 : Option (Grid 12) := box12112_2_gram162_run32Rows.map Grid.ofRows
private theorem box12112_2_gram162_run32_eq : (box12112_2_gram162_run0.bind (run row12112Orientation.signs 7 0x917691a476b376839183b3729362)) = box12112_2_gram162_run32 := by decide +kernel

private theorem box12112_2_gram162_run : box12112_2_gram161_left.bind (run row12112Orientation.signs 39 0x917691a476b376839183b3729362a1525132a2b1a251b321869053869286b1a590737063a152b132a2b19071a2518690b1a5a19476b391839073b563b2638063b372936286326532b13261326032) = box12112_2_gram162_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x917691a476b376839183b3729362a1525132a2b1a251b321869053869286b1a590737063a152b132a2b19071a2518690b1a5a19476b391839073b563b2638063b372936286326532b13261326032 box12112_2_gram162_run0_eq (box12112_2_gram162_run32_eq)

def box12112_2_gram162 : Tree 12 := .close 39 0x917691a476b376839183b3729362a1525132a2b1a251b321869053869286b1a590737063a152b132a2b19071a2518690b1a5a19476b391839073b563b2638063b372936286326532b13261326032
private theorem box12112_2_gram162_checked : box12112_2_gram162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram161_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram162_run (by decide +kernel)

private def box12112_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram161_right.bind (run row12112Orientation.signs 18 0xb194b983b873b372b962b832b1329271b321b1a5a1949183b563b263b37293626532b132))).map Grid.toRows)
private def box12112_2_gram163_run0 : Option (Grid 12) := box12112_2_gram163_run0Rows.map Grid.ofRows
private theorem box12112_2_gram163_run0_eq : (box12112_2_gram161_right.bind (run row12112Orientation.signs 18 0xb194b983b873b372b962b832b1329271b321b1a5a1949183b563b263b37293626532b132)) = box12112_2_gram163_run0 := by decide +kernel

private theorem box12112_2_gram163_run : box12112_2_gram161_right.bind (run row12112Orientation.signs 18 0xb194b983b873b372b962b832b1329271b321b1a5a1949183b563b263b37293626532b132) = box12112_2_gram163_run0 :=
  box12112_2_gram163_run0_eq

def box12112_2_gram163 : Tree 12 := .close 18 0xb194b983b873b372b962b832b1329271b321b1a5a1949183b563b263b37293626532b132
private theorem box12112_2_gram163_checked : box12112_2_gram163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram161_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram163_run (by decide +kernel)

def box12112_2_gram161 : Tree 12 := .split 40 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b37271327032b296728372819271902171838132728391839362b16286528152653281326132513292712130 3 6 (-26132656246120) box12112_2_gram162 box12112_2_gram163
private theorem box12112_2_gram161_checked : box12112_2_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram160_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram161_run box12112_2_gram161_left_eq box12112_2_gram161_right_eq box12112_2_gram162_checked box12112_2_gram163_checked

private def box12112_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram160_right.bind (run row12112Orientation.signs 32 0x63106198819691866194918381639362869064806198816380639052869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130))).map Grid.toRows)
private def box12112_2_gram164_run0 : Option (Grid 12) := box12112_2_gram164_run0Rows.map Grid.ofRows
private theorem box12112_2_gram164_run0_eq : (box12112_2_gram160_right.bind (run row12112Orientation.signs 32 0x63106198819691866194918381639362869064806198816380639052869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130)) = box12112_2_gram164_run0 := by decide +kernel

private def box12112_2_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram164_run0.bind (run row12112Orientation.signs 12 0x631061988196918661949183816393628690648061988163))).map Grid.toRows)
private def box12112_2_gram164_run32 : Option (Grid 12) := box12112_2_gram164_run32Rows.map Grid.ofRows
private theorem box12112_2_gram164_run32_eq : (box12112_2_gram164_run0.bind (run row12112Orientation.signs 12 0x631061988196918661949183816393628690648061988163)) = box12112_2_gram164_run32 := by decide +kernel

private theorem box12112_2_gram164_run : box12112_2_gram160_right.bind (run row12112Orientation.signs 44 0x63106198819691866194918381639362869064806198816380639052869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130) = box12112_2_gram164_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x63106198819691866194918381639362869064806198816380639052869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130 box12112_2_gram164_run0_eq (box12112_2_gram164_run32_eq)

def box12112_2_gram164 : Tree 12 := .close 44 0x63106198819691866194918381639362869064806198816380639052869092868063907186909052703290719021728586929582956270329271752172839183726393628152863265328132613251326032503292712130
private theorem box12112_2_gram164_checked : box12112_2_gram164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram160_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram164_run (by decide +kernel)

def box12112_2_gram160 : Tree 12 := .split 0 0x0 2 3 (61670800169574) box12112_2_gram161 box12112_2_gram164
private theorem box12112_2_gram160_checked : box12112_2_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram156_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram160_run box12112_2_gram160_left_eq box12112_2_gram160_right_eq box12112_2_gram161_checked box12112_2_gram164_checked

def box12112_2_gram156 : Tree 12 := .split 1 0x7263 2 8 (-133219048460435) box12112_2_gram157 box12112_2_gram160
private theorem box12112_2_gram156_checked : box12112_2_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram155_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram156_run box12112_2_gram156_left_eq box12112_2_gram156_right_eq box12112_2_gram157_checked box12112_2_gram160_checked

private def box12112_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram155_right.bind (run row12112Orientation.signs 1 0x9362))).map Grid.toRows)
private def box12112_2_gram165_run0 : Option (Grid 12) := box12112_2_gram165_run0Rows.map Grid.ofRows
private theorem box12112_2_gram165_run0_eq : (box12112_2_gram155_right.bind (run row12112Orientation.signs 1 0x9362)) = box12112_2_gram165_run0 := by decide +kernel

private theorem box12112_2_gram165_run : box12112_2_gram155_right.bind (run row12112Orientation.signs 1 0x9362) = box12112_2_gram165_run0 :=
  box12112_2_gram165_run0_eq

private def box12112_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram165_run0 0 0 2 8 (-133219048460435) false).map Grid.toRows)
private def box12112_2_gram165_left : Option (Grid 12) := box12112_2_gram165_leftRows.map Grid.ofRows
private theorem box12112_2_gram165_left_eq : splitChild? row12112Orientation.signs box12112_2_gram165_run0 0 0 2 8 (-133219048460435) false = box12112_2_gram165_left := by decide +kernel

private def box12112_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram165_run0 0 0 2 8 (-133219048460435) true).map Grid.toRows)
private def box12112_2_gram165_right : Option (Grid 12) := box12112_2_gram165_rightRows.map Grid.ofRows
private theorem box12112_2_gram165_right_eq : splitChild? row12112Orientation.signs box12112_2_gram165_run0 0 0 2 8 (-133219048460435) true = box12112_2_gram165_right := by decide +kernel

private def box12112_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram165_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728391838132))).map Grid.toRows)
private def box12112_2_gram166_run0 : Option (Grid 12) := box12112_2_gram166_run0Rows.map Grid.ofRows
private theorem box12112_2_gram166_run0_eq : (box12112_2_gram165_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728391838132)) = box12112_2_gram166_run0 := by decide +kernel

private theorem box12112_2_gram166_run : box12112_2_gram165_left.bind (run row12112Orientation.signs 9 0x728575217285752172857521728391838132) = box12112_2_gram166_run0 :=
  box12112_2_gram166_run0_eq

private def box12112_2_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram166_run0 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram166_left : Option (Grid 12) := box12112_2_gram166_leftRows.map Grid.ofRows
private theorem box12112_2_gram166_left_eq : splitChild? row12112Orientation.signs box12112_2_gram166_run0 0 0 2 3 (61670800169574) false = box12112_2_gram166_left := by decide +kernel

private def box12112_2_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram166_run0 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram166_right : Option (Grid 12) := box12112_2_gram166_rightRows.map Grid.ofRows
private theorem box12112_2_gram166_right_eq : splitChild? row12112Orientation.signs box12112_2_gram166_run0 0 0 2 3 (61670800169574) true = box12112_2_gram166_right := by decide +kernel

private def box12112_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram166_left.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690b37676838063907186907132703290717285869276327532713270327285b165a194728391839362906280528632753265328132613251326032503292712130))).map Grid.toRows)
private def box12112_2_gram167_run0 : Option (Grid 12) := box12112_2_gram167_run0Rows.map Grid.ofRows
private theorem box12112_2_gram167_run0_eq : (box12112_2_gram166_left.bind (run row12112Orientation.signs 32 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690b37676838063907186907132703290717285869276327532713270327285b165a194728391839362906280528632753265328132613251326032503292712130)) = box12112_2_gram167_run0 := by decide +kernel

private def box12112_2_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram167_run0.bind (run row12112Orientation.signs 24 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690))).map Grid.toRows)
private def box12112_2_gram167_run32 : Option (Grid 12) := box12112_2_gram167_run32Rows.map Grid.ofRows
private theorem box12112_2_gram167_run32_eq : (box12112_2_gram167_run0.bind (run row12112Orientation.signs 24 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690)) = box12112_2_gram167_run32 := by decide +kernel

private theorem box12112_2_gram167_run : box12112_2_gram166_left.bind (run row12112Orientation.signs 56 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690b37676838063907186907132703290717285869276327532713270327285b165a194728391839362906280528632753265328132613251326032503292712130) = box12112_2_gram167_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690b37676838063907186907132703290717285869276327532713270327285b165a194728391839362906280528632753265328132613251326032503292712130 box12112_2_gram167_run0_eq (box12112_2_gram167_run32_eq)

def box12112_2_gram167 : Tree 12 := .close 56 0xb873b863b37272b1b3218690b1a5b563b2638063b372b172b2637263b372a17290627132a25192867683b26372638690b37676838063907186907132703290717285869276327532713270327285b165a194728391839362906280528632753265328132613251326032503292712130
private theorem box12112_2_gram167_checked : box12112_2_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram166_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram167_run (by decide +kernel)

private def box12112_2_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram166_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130))).map Grid.toRows)
private def box12112_2_gram168_run0 : Option (Grid 12) := box12112_2_gram168_run0Rows.map Grid.ofRows
private theorem box12112_2_gram168_run0_eq : (box12112_2_gram166_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130)) = box12112_2_gram168_run0 := by decide +kernel

private theorem box12112_2_gram168_run : box12112_2_gram166_right.bind (run row12112Orientation.signs 6 0x829692868692863292712130) = box12112_2_gram168_run0 :=
  box12112_2_gram168_run0_eq

def box12112_2_gram168 : Tree 12 := .close 6 0x829692868692863292712130
private theorem box12112_2_gram168_checked : box12112_2_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram166_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram168_run (by decide +kernel)

def box12112_2_gram166 : Tree 12 := .split 9 0x728575217285752172857521728391838132 2 3 (61670800169574) box12112_2_gram167 box12112_2_gram168
private theorem box12112_2_gram166_checked : box12112_2_gram166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram165_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram166_run box12112_2_gram166_left_eq box12112_2_gram166_right_eq box12112_2_gram167_checked box12112_2_gram168_checked

private theorem box12112_2_gram169_run : box12112_2_gram165_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram165_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram165_right

private def box12112_2_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram165_right 0 0 2 3 (61670800169574) false).map Grid.toRows)
private def box12112_2_gram169_left : Option (Grid 12) := box12112_2_gram169_leftRows.map Grid.ofRows
private theorem box12112_2_gram169_left_eq : splitChild? row12112Orientation.signs box12112_2_gram165_right 0 0 2 3 (61670800169574) false = box12112_2_gram169_left := by decide +kernel

private def box12112_2_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram165_right 0 0 2 3 (61670800169574) true).map Grid.toRows)
private def box12112_2_gram169_right : Option (Grid 12) := box12112_2_gram169_rightRows.map Grid.ofRows
private theorem box12112_2_gram169_right_eq : splitChild? row12112Orientation.signs box12112_2_gram165_right 0 0 2 3 (61670800169574) true = box12112_2_gram169_right := by decide +kernel

private def box12112_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram169_left.bind (run row12112Orientation.signs 31 0x8296928686b3b873b372b832b321b1a5b563b263b372b263b372b17292717283b263b37271327281a19491828132b1657283b26381526532613251322130))).map Grid.toRows)
private def box12112_2_gram170_run0 : Option (Grid 12) := box12112_2_gram170_run0Rows.map Grid.ofRows
private theorem box12112_2_gram170_run0_eq : (box12112_2_gram169_left.bind (run row12112Orientation.signs 31 0x8296928686b3b873b372b832b321b1a5b563b263b372b263b372b17292717283b263b37271327281a19491828132b1657283b26381526532613251322130)) = box12112_2_gram170_run0 := by decide +kernel

private theorem box12112_2_gram170_run : box12112_2_gram169_left.bind (run row12112Orientation.signs 31 0x8296928686b3b873b372b832b321b1a5b563b263b372b263b372b17292717283b263b37271327281a19491828132b1657283b26381526532613251322130) = box12112_2_gram170_run0 :=
  box12112_2_gram170_run0_eq

def box12112_2_gram170 : Tree 12 := .close 31 0x8296928686b3b873b372b832b321b1a5b563b263b372b263b372b17292717283b263b37271327281a19491828132b1657283b26381526532613251322130
private theorem box12112_2_gram170_checked : box12112_2_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram169_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram170_run (by decide +kernel)

private def box12112_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram169_right.bind (run row12112Orientation.signs 32 0x80637132703290718690726380637132703290717683726371327032869076837263806390718690768371327032907186907263806370328690768372638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130))).map Grid.toRows)
private def box12112_2_gram171_run0 : Option (Grid 12) := box12112_2_gram171_run0Rows.map Grid.ofRows
private theorem box12112_2_gram171_run0_eq : (box12112_2_gram169_right.bind (run row12112Orientation.signs 32 0x80637132703290718690726380637132703290717683726371327032869076837263806390718690768371327032907186907263806370328690768372638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130)) = box12112_2_gram171_run0 := by decide +kernel

private def box12112_2_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram171_run0.bind (run row12112Orientation.signs 21 0x806371327032907186907263806371327032907176837263713270328690768372638063907186907683))).map Grid.toRows)
private def box12112_2_gram171_run32 : Option (Grid 12) := box12112_2_gram171_run32Rows.map Grid.ofRows
private theorem box12112_2_gram171_run32_eq : (box12112_2_gram171_run0.bind (run row12112Orientation.signs 21 0x806371327032907186907263806371327032907176837263713270328690768372638063907186907683)) = box12112_2_gram171_run32 := by decide +kernel

private theorem box12112_2_gram171_run : box12112_2_gram169_right.bind (run row12112Orientation.signs 53 0x80637132703290718690726380637132703290717683726371327032869076837263806390718690768371327032907186907263806370328690768372638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130) = box12112_2_gram171_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x80637132703290718690726380637132703290717683726371327032869076837263806390718690768371327032907186907263806370328690768372638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130 box12112_2_gram171_run0_eq (box12112_2_gram171_run32_eq)

private def box12112_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram171_run32 0 0 3 6 (-1872162220327) false).map Grid.toRows)
private def box12112_2_gram171_left : Option (Grid 12) := box12112_2_gram171_leftRows.map Grid.ofRows
private theorem box12112_2_gram171_left_eq : splitChild? row12112Orientation.signs box12112_2_gram171_run32 0 0 3 6 (-1872162220327) false = box12112_2_gram171_left := by decide +kernel

private def box12112_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram171_run32 0 0 3 6 (-1872162220327) true).map Grid.toRows)
private def box12112_2_gram171_right : Option (Grid 12) := box12112_2_gram171_rightRows.map Grid.ofRows
private theorem box12112_2_gram171_right_eq : splitChild? row12112Orientation.signs box12112_2_gram171_run32 0 0 3 6 (-1872162220327) true = box12112_2_gram171_right := by decide +kernel

private def box12112_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram171_left.bind (run row12112Orientation.signs 26 0xb1a5b563b372b17265327132513272b653867683b26365828690b376a1947683918380639362b162906286326132603290718690))).map Grid.toRows)
private def box12112_2_gram172_run0 : Option (Grid 12) := box12112_2_gram172_run0Rows.map Grid.ofRows
private theorem box12112_2_gram172_run0_eq : (box12112_2_gram171_left.bind (run row12112Orientation.signs 26 0xb1a5b563b372b17265327132513272b653867683b26365828690b376a1947683918380639362b162906286326132603290718690)) = box12112_2_gram172_run0 := by decide +kernel

private theorem box12112_2_gram172_run : box12112_2_gram171_left.bind (run row12112Orientation.signs 26 0xb1a5b563b372b17265327132513272b653867683b26365828690b376a1947683918380639362b162906286326132603290718690) = box12112_2_gram172_run0 :=
  box12112_2_gram172_run0_eq

def box12112_2_gram172 : Tree 12 := .close 26 0xb1a5b563b372b17265327132513272b653867683b26365828690b376a1947683918380639362b162906286326132603290718690
private theorem box12112_2_gram172_checked : box12112_2_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram172_run (by decide +kernel)

private def box12112_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram171_right.bind (run row12112Orientation.signs 28 0x321021b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683918380639362b162906265326132603290718690))).map Grid.toRows)
private def box12112_2_gram173_run0 : Option (Grid 12) := box12112_2_gram173_run0Rows.map Grid.ofRows
private theorem box12112_2_gram173_run0_eq : (box12112_2_gram171_right.bind (run row12112Orientation.signs 28 0x321021b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683918380639362b162906265326132603290718690)) = box12112_2_gram173_run0 := by decide +kernel

private theorem box12112_2_gram173_run : box12112_2_gram171_right.bind (run row12112Orientation.signs 28 0x321021b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683918380639362b162906265326132603290718690) = box12112_2_gram173_run0 :=
  box12112_2_gram173_run0_eq

def box12112_2_gram173 : Tree 12 := .close 28 0x321021b7b1a5b563b2637263b37265327132513253867683b26372638690b376a1947683918380639362b162906265326132603290718690
private theorem box12112_2_gram173_checked : box12112_2_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram173_run (by decide +kernel)

def box12112_2_gram171 : Tree 12 := .split 53 0x80637132703290718690726380637132703290717683726371327032869076837263806390718690768371327032907186907263806370328690768372638063869076838063869090717032728575217283918393629062865286326532813251326032927172302130 3 6 (-1872162220327) box12112_2_gram172 box12112_2_gram173
private theorem box12112_2_gram171_checked : box12112_2_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram171_run box12112_2_gram171_left_eq box12112_2_gram171_right_eq box12112_2_gram172_checked box12112_2_gram173_checked

def box12112_2_gram169 : Tree 12 := .split 0 0x0 2 3 (61670800169574) box12112_2_gram170 box12112_2_gram171
private theorem box12112_2_gram169_checked : box12112_2_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram165_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram169_run box12112_2_gram169_left_eq box12112_2_gram169_right_eq box12112_2_gram170_checked box12112_2_gram171_checked

def box12112_2_gram165 : Tree 12 := .split 1 0x9362 2 8 (-133219048460435) box12112_2_gram166 box12112_2_gram169
private theorem box12112_2_gram165_checked : box12112_2_gram165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram155_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram165_run box12112_2_gram165_left_eq box12112_2_gram165_right_eq box12112_2_gram166_checked box12112_2_gram169_checked

def box12112_2_gram155 : Tree 12 := .split 8 0x92715120728350636532513260322130 3 6 (-14002409233223) box12112_2_gram156 box12112_2_gram165
theorem box12112_2_gram155_checked : box12112_2_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram155_run box12112_2_gram155_left_eq box12112_2_gram155_right_eq box12112_2_gram156_checked box12112_2_gram165_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
