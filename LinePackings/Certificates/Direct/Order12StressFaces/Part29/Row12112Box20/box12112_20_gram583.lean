module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram557_right.bind (run row12112Orientation.signs 8 0x72857563726376835163516265326132))).map Grid.toRows)
private def box12112_20_gram583_run0 : Option (Grid 12) := box12112_20_gram583_run0Rows.map Grid.ofRows
private theorem box12112_20_gram583_run0_eq : (box12112_20_gram557_right.bind (run row12112Orientation.signs 8 0x72857563726376835163516265326132)) = box12112_20_gram583_run0 := by decide +kernel

private theorem box12112_20_gram583_run : box12112_20_gram557_right.bind (run row12112Orientation.signs 8 0x72857563726376835163516265326132) = box12112_20_gram583_run0 :=
  box12112_20_gram583_run0_eq

private def box12112_20_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram583_run0 0 0 2 8 (-138943994674911) false).map Grid.toRows)
private def box12112_20_gram583_left : Option (Grid 12) := box12112_20_gram583_leftRows.map Grid.ofRows
private theorem box12112_20_gram583_left_eq : splitChild? row12112Orientation.signs box12112_20_gram583_run0 0 0 2 8 (-138943994674911) false = box12112_20_gram583_left := by decide +kernel

private def box12112_20_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram583_run0 0 0 2 8 (-138943994674911) true).map Grid.toRows)
private def box12112_20_gram583_right : Option (Grid 12) := box12112_20_gram583_rightRows.map Grid.ofRows
private theorem box12112_20_gram583_right_eq : splitChild? row12112Orientation.signs box12112_20_gram583_run0 0 0 2 8 (-138943994674911) true = box12112_20_gram583_right := by decide +kernel

private def box12112_20_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram583_left.bind (run row12112Orientation.signs 4 0xb173b26372857283))).map Grid.toRows)
private def box12112_20_gram584_run0 : Option (Grid 12) := box12112_20_gram584_run0Rows.map Grid.ofRows
private theorem box12112_20_gram584_run0_eq : (box12112_20_gram583_left.bind (run row12112Orientation.signs 4 0xb173b26372857283)) = box12112_20_gram584_run0 := by decide +kernel

private theorem box12112_20_gram584_run : box12112_20_gram583_left.bind (run row12112Orientation.signs 4 0xb173b26372857283) = box12112_20_gram584_run0 :=
  box12112_20_gram584_run0_eq

private def box12112_20_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram584_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram584_left : Option (Grid 12) := box12112_20_gram584_leftRows.map Grid.ofRows
private theorem box12112_20_gram584_left_eq : splitChild? row12112Orientation.signs box12112_20_gram584_run0 0 0 2 3 (37750531277426) false = box12112_20_gram584_left := by decide +kernel

private def box12112_20_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram584_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram584_right : Option (Grid 12) := box12112_20_gram584_rightRows.map Grid.ofRows
private theorem box12112_20_gram584_right_eq : splitChild? row12112Orientation.signs box12112_20_gram584_run0 0 0 2 3 (37750531277426) true = box12112_20_gram584_right := by decide +kernel

private def box12112_20_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram584_left.bind (run row12112Orientation.signs 19 0x7285b263b37275327285b263b37275327285b263b372753272857283b263b372753251322130))).map Grid.toRows)
private def box12112_20_gram585_run0 : Option (Grid 12) := box12112_20_gram585_run0Rows.map Grid.ofRows
private theorem box12112_20_gram585_run0_eq : (box12112_20_gram584_left.bind (run row12112Orientation.signs 19 0x7285b263b37275327285b263b37275327285b263b372753272857283b263b372753251322130)) = box12112_20_gram585_run0 := by decide +kernel

private theorem box12112_20_gram585_run : box12112_20_gram584_left.bind (run row12112Orientation.signs 19 0x7285b263b37275327285b263b37275327285b263b372753272857283b263b372753251322130) = box12112_20_gram585_run0 :=
  box12112_20_gram585_run0_eq

private def box12112_20_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram585_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram585_left : Option (Grid 12) := box12112_20_gram585_leftRows.map Grid.ofRows
private theorem box12112_20_gram585_left_eq : splitChild? row12112Orientation.signs box12112_20_gram585_run0 0 0 3 6 (53227133008841) false = box12112_20_gram585_left := by decide +kernel

private def box12112_20_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram585_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram585_right : Option (Grid 12) := box12112_20_gram585_rightRows.map Grid.ofRows
private theorem box12112_20_gram585_right_eq : splitChild? row12112Orientation.signs box12112_20_gram585_run0 0 0 3 6 (53227133008841) true = box12112_20_gram585_right := by decide +kernel

private def box12112_20_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram585_left.bind (run row12112Orientation.signs 11 0xa3b6a6b2b372b263b37272857563b263768365326132))).map Grid.toRows)
private def box12112_20_gram586_run0 : Option (Grid 12) := box12112_20_gram586_run0Rows.map Grid.ofRows
private theorem box12112_20_gram586_run0_eq : (box12112_20_gram585_left.bind (run row12112Orientation.signs 11 0xa3b6a6b2b372b263b37272857563b263768365326132)) = box12112_20_gram586_run0 := by decide +kernel

private theorem box12112_20_gram586_run : box12112_20_gram585_left.bind (run row12112Orientation.signs 11 0xa3b6a6b2b372b263b37272857563b263768365326132) = box12112_20_gram586_run0 :=
  box12112_20_gram586_run0_eq

private def box12112_20_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram586_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram586_left : Option (Grid 12) := box12112_20_gram586_leftRows.map Grid.ofRows
private theorem box12112_20_gram586_left_eq : splitChild? row12112Orientation.signs box12112_20_gram586_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram586_left := by decide +kernel

private def box12112_20_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram586_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram586_right : Option (Grid 12) := box12112_20_gram586_rightRows.map Grid.ofRows
private theorem box12112_20_gram586_right_eq : splitChild? row12112Orientation.signs box12112_20_gram586_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram586_right := by decide +kernel

private def box12112_20_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram586_left.bind (run row12112Orientation.signs 11 0xa253a3b5b563b372a3b67285a6b2b3727532a2857283))).map Grid.toRows)
private def box12112_20_gram587_run0 : Option (Grid 12) := box12112_20_gram587_run0Rows.map Grid.ofRows
private theorem box12112_20_gram587_run0_eq : (box12112_20_gram586_left.bind (run row12112Orientation.signs 11 0xa253a3b5b563b372a3b67285a6b2b3727532a2857283)) = box12112_20_gram587_run0 := by decide +kernel

private theorem box12112_20_gram587_run : box12112_20_gram586_left.bind (run row12112Orientation.signs 11 0xa253a3b5b563b372a3b67285a6b2b3727532a2857283) = box12112_20_gram587_run0 :=
  box12112_20_gram587_run0_eq

private def box12112_20_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram587_run0 0 0 2 3 (31078125070838) false).map Grid.toRows)
private def box12112_20_gram587_left : Option (Grid 12) := box12112_20_gram587_leftRows.map Grid.ofRows
private theorem box12112_20_gram587_left_eq : splitChild? row12112Orientation.signs box12112_20_gram587_run0 0 0 2 3 (31078125070838) false = box12112_20_gram587_left := by decide +kernel

private def box12112_20_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram587_run0 0 0 2 3 (31078125070838) true).map Grid.toRows)
private def box12112_20_gram587_right : Option (Grid 12) := box12112_20_gram587_rightRows.map Grid.ofRows
private theorem box12112_20_gram587_right_eq : splitChild? row12112Orientation.signs box12112_20_gram587_run0 0 0 2 3 (31078125070838) true = box12112_20_gram587_right := by decide +kernel

private def box12112_20_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram587_left.bind (run row12112Orientation.signs 16 0x51bab1a5a152b532b132a2b8a8b5b873b563b2635163b372b362b83251322130))).map Grid.toRows)
private def box12112_20_gram588_run0 : Option (Grid 12) := box12112_20_gram588_run0Rows.map Grid.ofRows
private theorem box12112_20_gram588_run0_eq : (box12112_20_gram587_left.bind (run row12112Orientation.signs 16 0x51bab1a5a152b532b132a2b8a8b5b873b563b2635163b372b362b83251322130)) = box12112_20_gram588_run0 := by decide +kernel

private theorem box12112_20_gram588_run : box12112_20_gram587_left.bind (run row12112Orientation.signs 16 0x51bab1a5a152b532b132a2b8a8b5b873b563b2635163b372b362b83251322130) = box12112_20_gram588_run0 :=
  box12112_20_gram588_run0_eq

def box12112_20_gram588 : Tree 12 := .close 16 0x51bab1a5a152b532b132a2b8a8b5b873b563b2635163b372b362b83251322130
private theorem box12112_20_gram588_checked : box12112_20_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram588_run (by decide +kernel)

private def box12112_20_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram587_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130))).map Grid.toRows)
private def box12112_20_gram589_run0 : Option (Grid 12) := box12112_20_gram589_run0Rows.map Grid.ofRows
private theorem box12112_20_gram589_run0_eq : (box12112_20_gram587_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130)) = box12112_20_gram589_run0 := by decide +kernel

private theorem box12112_20_gram589_run : box12112_20_gram587_right.bind (run row12112Orientation.signs 6 0x51bab1a5a152b13251322130) = box12112_20_gram589_run0 :=
  box12112_20_gram589_run0_eq

def box12112_20_gram589 : Tree 12 := .close 6 0x51bab1a5a152b13251322130
private theorem box12112_20_gram589_checked : box12112_20_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram589_run (by decide +kernel)

def box12112_20_gram587 : Tree 12 := .split 11 0xa253a3b5b563b372a3b67285a6b2b3727532a2857283 2 3 (31078125070838) box12112_20_gram588 box12112_20_gram589
private theorem box12112_20_gram587_checked : box12112_20_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram586_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram587_run box12112_20_gram587_left_eq box12112_20_gram587_right_eq box12112_20_gram588_checked box12112_20_gram589_checked

private def box12112_20_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram586_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5b532b132813251325386a186a8b5b873b863b563b2638163b372a63286326532a3b57283b563516353828652))).map Grid.toRows)
private def box12112_20_gram590_run0 : Option (Grid 12) := box12112_20_gram590_run0Rows.map Grid.ofRows
private theorem box12112_20_gram590_run0_eq : (box12112_20_gram586_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5b532b132813251325386a186a8b5b873b863b563b2638163b372a63286326532a3b57283b563516353828652)) = box12112_20_gram590_run0 := by decide +kernel

private theorem box12112_20_gram590_run : box12112_20_gram586_right.bind (run row12112Orientation.signs 26 0x51baa1b8a8b5b1a5b532b132813251325386a186a8b5b873b863b563b2638163b372a63286326532a3b57283b563516353828652) = box12112_20_gram590_run0 :=
  box12112_20_gram590_run0_eq

def box12112_20_gram590 : Tree 12 := .close 26 0x51baa1b8a8b5b1a5b532b132813251325386a186a8b5b873b863b563b2638163b372a63286326532a3b57283b563516353828652
private theorem box12112_20_gram590_checked : box12112_20_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram586_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram590_run (by decide +kernel)

def box12112_20_gram586 : Tree 12 := .split 11 0xa3b6a6b2b372b263b37272857563b263768365326132 2 8 (-150397822255977) box12112_20_gram587 box12112_20_gram590
private theorem box12112_20_gram586_checked : box12112_20_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram585_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram586_run box12112_20_gram586_left_eq box12112_20_gram586_right_eq box12112_20_gram587_checked box12112_20_gram590_checked

private def box12112_20_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram585_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673b563b263b372b362a6327632a3b8a2b8a8b5728572b3b873b563b263b372b362a15275b8a2b8a3b6a8b57285b873b5637563b2635163a6b2b372b36265326132))).map Grid.toRows)
private def box12112_20_gram591_run0 : Option (Grid 12) := box12112_20_gram591_run0Rows.map Grid.ofRows
private theorem box12112_20_gram591_run0_eq : (box12112_20_gram585_right.bind (run row12112Orientation.signs 32 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673b563b263b372b362a6327632a3b8a2b8a8b5728572b3b873b563b263b372b362a15275b8a2b8a3b6a8b57285b873b5637563b2635163a6b2b372b36265326132)) = box12112_20_gram591_run0 := by decide +kernel

private def box12112_20_gram591_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram591_run0.bind (run row12112Orientation.signs 27 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673))).map Grid.toRows)
private def box12112_20_gram591_run32 : Option (Grid 12) := box12112_20_gram591_run32Rows.map Grid.ofRows
private theorem box12112_20_gram591_run32_eq : (box12112_20_gram591_run0.bind (run row12112Orientation.signs 27 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673)) = box12112_20_gram591_run32 := by decide +kernel

private theorem box12112_20_gram591_run : box12112_20_gram585_right.bind (run row12112Orientation.signs 59 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673b563b263b372b362a6327632a3b8a2b8a8b5728572b3b873b563b263b372b362a15275b8a2b8a3b6a8b57285b873b5637563b2635163a6b2b372b36265326132) = box12112_20_gram591_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673b563b263b372b362a6327632a3b8a2b8a8b5728572b3b873b563b263b372b362a15275b8a2b8a3b6a8b57285b873b5637563b2635163a6b2b372b36265326132 box12112_20_gram591_run0_eq (box12112_20_gram591_run32_eq)

def box12112_20_gram591 : Tree 12 := .close 59 0xb1a4a194b1839183815393628152b43242513251532154ba51ba928642a5a16582b3b132a132a6b8a2b8a8b5a3b5a28586b3b8738673b563b263b372b362a6327632a3b8a2b8a8b5728572b3b873b563b263b372b362a15275b8a2b8a3b6a8b57285b873b5637563b2635163a6b2b372b36265326132
private theorem box12112_20_gram591_checked : box12112_20_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram585_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram591_run (by decide +kernel)

def box12112_20_gram585 : Tree 12 := .split 19 0x7285b263b37275327285b263b37275327285b263b372753272857283b263b372753251322130 3 6 (53227133008841) box12112_20_gram586 box12112_20_gram591
private theorem box12112_20_gram585_checked : box12112_20_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram584_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram585_run box12112_20_gram585_left_eq box12112_20_gram585_right_eq box12112_20_gram586_checked box12112_20_gram591_checked

private def box12112_20_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram584_right.bind (run row12112Orientation.signs 24 0x72857532713292717285753271327285b063b372917275327285b263b372753272857283b263b3727532513260322130))).map Grid.toRows)
private def box12112_20_gram592_run0 : Option (Grid 12) := box12112_20_gram592_run0Rows.map Grid.ofRows
private theorem box12112_20_gram592_run0_eq : (box12112_20_gram584_right.bind (run row12112Orientation.signs 24 0x72857532713292717285753271327285b063b372917275327285b263b372753272857283b263b3727532513260322130)) = box12112_20_gram592_run0 := by decide +kernel

private theorem box12112_20_gram592_run : box12112_20_gram584_right.bind (run row12112Orientation.signs 24 0x72857532713292717285753271327285b063b372917275327285b263b372753272857283b263b3727532513260322130) = box12112_20_gram592_run0 :=
  box12112_20_gram592_run0_eq

private def box12112_20_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram592_run0 0 0 3 6 (53227133008841) false).map Grid.toRows)
private def box12112_20_gram592_left : Option (Grid 12) := box12112_20_gram592_leftRows.map Grid.ofRows
private theorem box12112_20_gram592_left_eq : splitChild? row12112Orientation.signs box12112_20_gram592_run0 0 0 3 6 (53227133008841) false = box12112_20_gram592_left := by decide +kernel

private def box12112_20_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram592_run0 0 0 3 6 (53227133008841) true).map Grid.toRows)
private def box12112_20_gram592_right : Option (Grid 12) := box12112_20_gram592_rightRows.map Grid.ofRows
private theorem box12112_20_gram592_right_eq : splitChild? row12112Orientation.signs box12112_20_gram592_run0 0 0 3 6 (53227133008841) true = box12112_20_gram592_right := by decide +kernel

private def box12112_20_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram592_left.bind (run row12112Orientation.signs 25 0xb132b032a8b5b563b372b263b372b263b372b263b372b263b372b263b372b263b372a0525032b26350639362653261326032))).map Grid.toRows)
private def box12112_20_gram593_run0 : Option (Grid 12) := box12112_20_gram593_run0Rows.map Grid.ofRows
private theorem box12112_20_gram593_run0_eq : (box12112_20_gram592_left.bind (run row12112Orientation.signs 25 0xb132b032a8b5b563b372b263b372b263b372b263b372b263b372b263b372b263b372a0525032b26350639362653261326032)) = box12112_20_gram593_run0 := by decide +kernel

private theorem box12112_20_gram593_run : box12112_20_gram592_left.bind (run row12112Orientation.signs 25 0xb132b032a8b5b563b372b263b372b263b372b263b372b263b372b263b372b263b372a0525032b26350639362653261326032) = box12112_20_gram593_run0 :=
  box12112_20_gram593_run0_eq

private def box12112_20_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram593_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram593_left : Option (Grid 12) := box12112_20_gram593_leftRows.map Grid.ofRows
private theorem box12112_20_gram593_left_eq : splitChild? row12112Orientation.signs box12112_20_gram593_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram593_left := by decide +kernel

private def box12112_20_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram593_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram593_right : Option (Grid 12) := box12112_20_gram593_rightRows.map Grid.ofRows
private theorem box12112_20_gram593_right_eq : splitChild? row12112Orientation.signs box12112_20_gram593_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram593_right := by decide +kernel

private def box12112_20_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram593_left.bind (run row12112Orientation.signs 27 0x51a4a152a2b1546151bab1a5a1949183b563b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132))).map Grid.toRows)
private def box12112_20_gram594_run0 : Option (Grid 12) := box12112_20_gram594_run0Rows.map Grid.ofRows
private theorem box12112_20_gram594_run0_eq : (box12112_20_gram593_left.bind (run row12112Orientation.signs 27 0x51a4a152a2b1546151bab1a5a1949183b563b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132)) = box12112_20_gram594_run0 := by decide +kernel

private theorem box12112_20_gram594_run : box12112_20_gram593_left.bind (run row12112Orientation.signs 27 0x51a4a152a2b1546151bab1a5a1949183b563b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132) = box12112_20_gram594_run0 :=
  box12112_20_gram594_run0_eq

def box12112_20_gram594 : Tree 12 := .close 27 0x51a4a152a2b1546151bab1a5a1949183b563b3729362a152a2b19271a150a0b8a8b5b1a5a2857285a1947283918350828052b8328132
private theorem box12112_20_gram594_checked : box12112_20_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram593_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram594_run (by decide +kernel)

private def box12112_20_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram593_right.bind (run row12112Orientation.signs 6 0xb3727285b263b37275327285))).map Grid.toRows)
private def box12112_20_gram595_run0 : Option (Grid 12) := box12112_20_gram595_run0Rows.map Grid.ofRows
private theorem box12112_20_gram595_run0_eq : (box12112_20_gram593_right.bind (run row12112Orientation.signs 6 0xb3727285b263b37275327285)) = box12112_20_gram595_run0 := by decide +kernel

private theorem box12112_20_gram595_run : box12112_20_gram593_right.bind (run row12112Orientation.signs 6 0xb3727285b263b37275327285) = box12112_20_gram595_run0 :=
  box12112_20_gram595_run0_eq

private def box12112_20_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram595_run0 0 0 2 3 (44422937484014) false).map Grid.toRows)
private def box12112_20_gram595_left : Option (Grid 12) := box12112_20_gram595_leftRows.map Grid.ofRows
private theorem box12112_20_gram595_left_eq : splitChild? row12112Orientation.signs box12112_20_gram595_run0 0 0 2 3 (44422937484014) false = box12112_20_gram595_left := by decide +kernel

private def box12112_20_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram595_run0 0 0 2 3 (44422937484014) true).map Grid.toRows)
private def box12112_20_gram595_right : Option (Grid 12) := box12112_20_gram595_rightRows.map Grid.ofRows
private theorem box12112_20_gram595_right_eq : splitChild? row12112Orientation.signs box12112_20_gram595_run0 0 0 2 3 (44422937484014) true = box12112_20_gram595_right := by decide +kernel

private def box12112_20_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram595_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b5635382b37291626532b132613251322130))).map Grid.toRows)
private def box12112_20_gram596_run0 : Option (Grid 12) := box12112_20_gram596_run0Rows.map Grid.ofRows
private theorem box12112_20_gram596_run0_eq : (box12112_20_gram595_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b5635382b37291626532b132613251322130)) = box12112_20_gram596_run0 := by decide +kernel

private theorem box12112_20_gram596_run : box12112_20_gram595_left.bind (run row12112Orientation.signs 12 0x51bab1a5a194b5635382b37291626532b132613251322130) = box12112_20_gram596_run0 :=
  box12112_20_gram596_run0_eq

def box12112_20_gram596 : Tree 12 := .close 12 0x51bab1a5a194b5635382b37291626532b132613251322130
private theorem box12112_20_gram596_checked : box12112_20_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram595_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram596_run (by decide +kernel)

private def box12112_20_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram595_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130))).map Grid.toRows)
private def box12112_20_gram597_run0 : Option (Grid 12) := box12112_20_gram597_run0Rows.map Grid.ofRows
private theorem box12112_20_gram597_run0_eq : (box12112_20_gram595_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130)) = box12112_20_gram597_run0 := by decide +kernel

private theorem box12112_20_gram597_run : box12112_20_gram595_right.bind (run row12112Orientation.signs 8 0xb1a5a1949183b563b132813251322130) = box12112_20_gram597_run0 :=
  box12112_20_gram597_run0_eq

def box12112_20_gram597 : Tree 12 := .close 8 0xb1a5a1949183b563b132813251322130
private theorem box12112_20_gram597_checked : box12112_20_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram595_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram597_run (by decide +kernel)

def box12112_20_gram595 : Tree 12 := .split 6 0xb3727285b263b37275327285 2 3 (44422937484014) box12112_20_gram596 box12112_20_gram597
private theorem box12112_20_gram595_checked : box12112_20_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram593_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram595_run box12112_20_gram595_left_eq box12112_20_gram595_right_eq box12112_20_gram596_checked box12112_20_gram597_checked

def box12112_20_gram593 : Tree 12 := .split 25 0xb132b032a8b5b563b372b263b372b263b372b263b372b263b372b263b372b263b372a0525032b26350639362653261326032 2 8 (-150397822255977) box12112_20_gram594 box12112_20_gram595
private theorem box12112_20_gram593_checked : box12112_20_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram592_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram593_run box12112_20_gram593_left_eq box12112_20_gram593_right_eq box12112_20_gram594_checked box12112_20_gram595_checked

private def box12112_20_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram592_right.bind (run row12112Orientation.signs 21 0xb132b032b372b563b263b372b362b263b37272857563b263b372a052503276838673b263506376326532))).map Grid.toRows)
private def box12112_20_gram598_run0 : Option (Grid 12) := box12112_20_gram598_run0Rows.map Grid.ofRows
private theorem box12112_20_gram598_run0_eq : (box12112_20_gram592_right.bind (run row12112Orientation.signs 21 0xb132b032b372b563b263b372b362b263b37272857563b263b372a052503276838673b263506376326532)) = box12112_20_gram598_run0 := by decide +kernel

private theorem box12112_20_gram598_run : box12112_20_gram592_right.bind (run row12112Orientation.signs 21 0xb132b032b372b563b263b372b362b263b37272857563b263b372a052503276838673b263506376326532) = box12112_20_gram598_run0 :=
  box12112_20_gram598_run0_eq

private def box12112_20_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram598_run0 0 0 2 8 (-150397822255977) false).map Grid.toRows)
private def box12112_20_gram598_left : Option (Grid 12) := box12112_20_gram598_leftRows.map Grid.ofRows
private theorem box12112_20_gram598_left_eq : splitChild? row12112Orientation.signs box12112_20_gram598_run0 0 0 2 8 (-150397822255977) false = box12112_20_gram598_left := by decide +kernel

private def box12112_20_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram598_run0 0 0 2 8 (-150397822255977) true).map Grid.toRows)
private def box12112_20_gram598_right : Option (Grid 12) := box12112_20_gram598_rightRows.map Grid.ofRows
private theorem box12112_20_gram598_right_eq : splitChild? row12112Orientation.signs box12112_20_gram598_run0 0 0 2 8 (-150397822255977) true = box12112_20_gram598_right := by decide +kernel

private def box12112_20_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram598_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a1527132a2b1b321a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a150a0b8a8b5a2857285728350828062b832))).map Grid.toRows)
private def box12112_20_gram599_run0 : Option (Grid 12) := box12112_20_gram599_run0Rows.map Grid.ofRows
private theorem box12112_20_gram599_run0_eq : (box12112_20_gram598_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a1527132a2b1b321a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a150a0b8a8b5a2857285728350828062b832)) = box12112_20_gram599_run0 := by decide +kernel

private theorem box12112_20_gram599_run : box12112_20_gram598_left.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563b3729172a1527132a2b1b321a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a150a0b8a8b5a2857285728350828062b832) = box12112_20_gram599_run0 :=
  box12112_20_gram599_run0_eq

def box12112_20_gram599 : Tree 12 := .close 32 0x51bab1a5a194b563b3729172a1527132a2b1b321a150a0b8a8b5b1a57285a194b5637563b26376b2b37291727132a150a0b8a8b5a2857285728350828062b832
private theorem box12112_20_gram599_checked : box12112_20_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram598_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram599_run (by decide +kernel)

private def box12112_20_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram598_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285))).map Grid.toRows)
private def box12112_20_gram600_run0 : Option (Grid 12) := box12112_20_gram600_run0Rows.map Grid.ofRows
private theorem box12112_20_gram600_run0_eq : (box12112_20_gram598_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285)) = box12112_20_gram600_run0 := by decide +kernel

private theorem box12112_20_gram600_run : box12112_20_gram598_right.bind (run row12112Orientation.signs 4 0xb372b263b3727285) = box12112_20_gram600_run0 :=
  box12112_20_gram600_run0_eq

private def box12112_20_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram600_run0 0 0 2 3 (44422937484014) false).map Grid.toRows)
private def box12112_20_gram600_left : Option (Grid 12) := box12112_20_gram600_leftRows.map Grid.ofRows
private theorem box12112_20_gram600_left_eq : splitChild? row12112Orientation.signs box12112_20_gram600_run0 0 0 2 3 (44422937484014) false = box12112_20_gram600_left := by decide +kernel

private def box12112_20_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram600_run0 0 0 2 3 (44422937484014) true).map Grid.toRows)
private def box12112_20_gram600_right : Option (Grid 12) := box12112_20_gram600_rightRows.map Grid.ofRows
private theorem box12112_20_gram600_right_eq : splitChild? row12112Orientation.signs box12112_20_gram600_run0 0 0 2 3 (44422937484014) true = box12112_20_gram600_right := by decide +kernel

private def box12112_20_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram600_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382b372b36291626532b132613251322130))).map Grid.toRows)
private def box12112_20_gram601_run0 : Option (Grid 12) := box12112_20_gram601_run0Rows.map Grid.ofRows
private theorem box12112_20_gram601_run0_eq : (box12112_20_gram600_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382b372b36291626532b132613251322130)) = box12112_20_gram601_run0 := by decide +kernel

private theorem box12112_20_gram601_run : box12112_20_gram600_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5635382b372b36291626532b132613251322130) = box12112_20_gram601_run0 :=
  box12112_20_gram601_run0_eq

def box12112_20_gram601 : Tree 12 := .close 12 0xb1a5a194b5635382b372b36291626532b132613251322130
private theorem box12112_20_gram601_checked : box12112_20_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram601_run (by decide +kernel)

private def box12112_20_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram600_right.bind (run row12112Orientation.signs 6 0xb1a5a1949162613251322130))).map Grid.toRows)
private def box12112_20_gram602_run0 : Option (Grid 12) := box12112_20_gram602_run0Rows.map Grid.ofRows
private theorem box12112_20_gram602_run0_eq : (box12112_20_gram600_right.bind (run row12112Orientation.signs 6 0xb1a5a1949162613251322130)) = box12112_20_gram602_run0 := by decide +kernel

private theorem box12112_20_gram602_run : box12112_20_gram600_right.bind (run row12112Orientation.signs 6 0xb1a5a1949162613251322130) = box12112_20_gram602_run0 :=
  box12112_20_gram602_run0_eq

def box12112_20_gram602 : Tree 12 := .close 6 0xb1a5a1949162613251322130
private theorem box12112_20_gram602_checked : box12112_20_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram600_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram602_run (by decide +kernel)

def box12112_20_gram600 : Tree 12 := .split 4 0xb372b263b3727285 2 3 (44422937484014) box12112_20_gram601 box12112_20_gram602
private theorem box12112_20_gram600_checked : box12112_20_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram598_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram600_run box12112_20_gram600_left_eq box12112_20_gram600_right_eq box12112_20_gram601_checked box12112_20_gram602_checked

def box12112_20_gram598 : Tree 12 := .split 21 0xb132b032b372b563b263b372b362b263b37272857563b263b372a052503276838673b263506376326532 2 8 (-150397822255977) box12112_20_gram599 box12112_20_gram600
private theorem box12112_20_gram598_checked : box12112_20_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram592_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram598_run box12112_20_gram598_left_eq box12112_20_gram598_right_eq box12112_20_gram599_checked box12112_20_gram600_checked

def box12112_20_gram592 : Tree 12 := .split 24 0x72857532713292717285753271327285b063b372917275327285b263b372753272857283b263b3727532513260322130 3 6 (53227133008841) box12112_20_gram593 box12112_20_gram598
private theorem box12112_20_gram592_checked : box12112_20_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram584_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram592_run box12112_20_gram592_left_eq box12112_20_gram592_right_eq box12112_20_gram593_checked box12112_20_gram598_checked

def box12112_20_gram584 : Tree 12 := .split 4 0xb173b26372857283 2 3 (37750531277426) box12112_20_gram585 box12112_20_gram592
private theorem box12112_20_gram584_checked : box12112_20_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram583_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram584_run box12112_20_gram584_left_eq box12112_20_gram584_right_eq box12112_20_gram585_checked box12112_20_gram592_checked

private def box12112_20_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram583_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b173b26372838652))).map Grid.toRows)
private def box12112_20_gram603_run0 : Option (Grid 12) := box12112_20_gram603_run0Rows.map Grid.ofRows
private theorem box12112_20_gram603_run0_eq : (box12112_20_gram583_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b173b26372838652)) = box12112_20_gram603_run0 := by decide +kernel

private theorem box12112_20_gram603_run : box12112_20_gram583_right.bind (run row12112Orientation.signs 8 0xb263b372b263b372b173b26372838652) = box12112_20_gram603_run0 :=
  box12112_20_gram603_run0_eq

private def box12112_20_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram603_run0 0 0 2 3 (37750531277426) false).map Grid.toRows)
private def box12112_20_gram603_left : Option (Grid 12) := box12112_20_gram603_leftRows.map Grid.ofRows
private theorem box12112_20_gram603_left_eq : splitChild? row12112Orientation.signs box12112_20_gram603_run0 0 0 2 3 (37750531277426) false = box12112_20_gram603_left := by decide +kernel

private def box12112_20_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram603_run0 0 0 2 3 (37750531277426) true).map Grid.toRows)
private def box12112_20_gram603_right : Option (Grid 12) := box12112_20_gram603_rightRows.map Grid.ofRows
private theorem box12112_20_gram603_right_eq : splitChild? row12112Orientation.signs box12112_20_gram603_run0 0 0 2 3 (37750531277426) true = box12112_20_gram603_right := by decide +kernel

private def box12112_20_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram603_left.bind (run row12112Orientation.signs 26 0xb194b493b9639163b3729362b432b1326132213042104297b387b9869386928632867283b873b863b26382636382b37286322130))).map Grid.toRows)
private def box12112_20_gram604_run0 : Option (Grid 12) := box12112_20_gram604_run0Rows.map Grid.ofRows
private theorem box12112_20_gram604_run0_eq : (box12112_20_gram603_left.bind (run row12112Orientation.signs 26 0xb194b493b9639163b3729362b432b1326132213042104297b387b9869386928632867283b873b863b26382636382b37286322130)) = box12112_20_gram604_run0 := by decide +kernel

private theorem box12112_20_gram604_run : box12112_20_gram603_left.bind (run row12112Orientation.signs 26 0xb194b493b9639163b3729362b432b1326132213042104297b387b9869386928632867283b873b863b26382636382b37286322130) = box12112_20_gram604_run0 :=
  box12112_20_gram604_run0_eq

def box12112_20_gram604 : Tree 12 := .close 26 0xb194b493b9639163b3729362b432b1326132213042104297b387b9869386928632867283b873b863b26382636382b37286322130
private theorem box12112_20_gram604_checked : box12112_20_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram603_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram604_run (by decide +kernel)

private def box12112_20_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram603_right.bind (run row12112Orientation.signs 26 0x853282513251532151bab1a5a152b532b13281325132a2b85386a8b5b8738163b372b8328632b5328673b263b372763272832130))).map Grid.toRows)
private def box12112_20_gram605_run0 : Option (Grid 12) := box12112_20_gram605_run0Rows.map Grid.ofRows
private theorem box12112_20_gram605_run0_eq : (box12112_20_gram603_right.bind (run row12112Orientation.signs 26 0x853282513251532151bab1a5a152b532b13281325132a2b85386a8b5b8738163b372b8328632b5328673b263b372763272832130)) = box12112_20_gram605_run0 := by decide +kernel

private theorem box12112_20_gram605_run : box12112_20_gram603_right.bind (run row12112Orientation.signs 26 0x853282513251532151bab1a5a152b532b13281325132a2b85386a8b5b8738163b372b8328632b5328673b263b372763272832130) = box12112_20_gram605_run0 :=
  box12112_20_gram605_run0_eq

def box12112_20_gram605 : Tree 12 := .close 26 0x853282513251532151bab1a5a152b532b13281325132a2b85386a8b5b8738163b372b8328632b5328673b263b372763272832130
private theorem box12112_20_gram605_checked : box12112_20_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram603_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram605_run (by decide +kernel)

def box12112_20_gram603 : Tree 12 := .split 8 0xb263b372b263b372b173b26372838652 2 3 (37750531277426) box12112_20_gram604 box12112_20_gram605
private theorem box12112_20_gram603_checked : box12112_20_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram583_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram603_run box12112_20_gram603_left_eq box12112_20_gram603_right_eq box12112_20_gram604_checked box12112_20_gram605_checked

def box12112_20_gram583 : Tree 12 := .split 8 0x72857563726376835163516265326132 2 8 (-138943994674911) box12112_20_gram584 box12112_20_gram603
theorem box12112_20_gram583_checked : box12112_20_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram557_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram583_run box12112_20_gram583_left_eq box12112_20_gram583_right_eq box12112_20_gram584_checked box12112_20_gram603_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
