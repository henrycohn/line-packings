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
private theorem box12112_30_gram594_run : box12112_30_gram593_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram593_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram593_left

private def box12112_30_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram593_left 0 0 2 3 (77102596854238) false).map Grid.toRows)
private def box12112_30_gram594_left : Option (Grid 12) := box12112_30_gram594_leftRows.map Grid.ofRows
private theorem box12112_30_gram594_left_eq : splitChild? row12112Orientation.signs box12112_30_gram593_left 0 0 2 3 (77102596854238) false = box12112_30_gram594_left := by decide +kernel

private def box12112_30_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram593_left 0 0 2 3 (77102596854238) true).map Grid.toRows)
private def box12112_30_gram594_right : Option (Grid 12) := box12112_30_gram594_rightRows.map Grid.ofRows
private theorem box12112_30_gram594_right_eq : splitChild? row12112Orientation.signs box12112_30_gram593_left 0 0 2 3 (77102596854238) true = box12112_30_gram594_right := by decide +kernel

private def box12112_30_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram594_left.bind (run row12112Orientation.signs 2 0x51322130))).map Grid.toRows)
private def box12112_30_gram595_run0 : Option (Grid 12) := box12112_30_gram595_run0Rows.map Grid.ofRows
private theorem box12112_30_gram595_run0_eq : (box12112_30_gram594_left.bind (run row12112Orientation.signs 2 0x51322130)) = box12112_30_gram595_run0 := by decide +kernel

private theorem box12112_30_gram595_run : box12112_30_gram594_left.bind (run row12112Orientation.signs 2 0x51322130) = box12112_30_gram595_run0 :=
  box12112_30_gram595_run0_eq

private def box12112_30_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram595_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram595_left : Option (Grid 12) := box12112_30_gram595_leftRows.map Grid.ofRows
private theorem box12112_30_gram595_left_eq : splitChild? row12112Orientation.signs box12112_30_gram595_run0 0 0 3 6 (10076956707081) false = box12112_30_gram595_left := by decide +kernel

private def box12112_30_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram595_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram595_right : Option (Grid 12) := box12112_30_gram595_rightRows.map Grid.ofRows
private theorem box12112_30_gram595_right_eq : splitChild? row12112Orientation.signs box12112_30_gram595_run0 0 0 3 6 (10076956707081) true = box12112_30_gram595_right := by decide +kernel

private def box12112_30_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram595_left.bind (run row12112Orientation.signs 4 0x7263b16365326132))).map Grid.toRows)
private def box12112_30_gram596_run0 : Option (Grid 12) := box12112_30_gram596_run0Rows.map Grid.ofRows
private theorem box12112_30_gram596_run0_eq : (box12112_30_gram595_left.bind (run row12112Orientation.signs 4 0x7263b16365326132)) = box12112_30_gram596_run0 := by decide +kernel

private theorem box12112_30_gram596_run : box12112_30_gram595_left.bind (run row12112Orientation.signs 4 0x7263b16365326132) = box12112_30_gram596_run0 :=
  box12112_30_gram596_run0_eq

private def box12112_30_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram596_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram596_left : Option (Grid 12) := box12112_30_gram596_leftRows.map Grid.ofRows
private theorem box12112_30_gram596_left_eq : splitChild? row12112Orientation.signs box12112_30_gram596_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram596_left := by decide +kernel

private def box12112_30_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram596_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram596_right : Option (Grid 12) := box12112_30_gram596_rightRows.map Grid.ofRows
private theorem box12112_30_gram596_right_eq : splitChild? row12112Orientation.signs box12112_30_gram596_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram596_right := by decide +kernel

private def box12112_30_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram596_left.bind (run row12112Orientation.signs 4 0x8652653272835382))).map Grid.toRows)
private def box12112_30_gram597_run0 : Option (Grid 12) := box12112_30_gram597_run0Rows.map Grid.ofRows
private theorem box12112_30_gram597_run0_eq : (box12112_30_gram596_left.bind (run row12112Orientation.signs 4 0x8652653272835382)) = box12112_30_gram597_run0 := by decide +kernel

private theorem box12112_30_gram597_run : box12112_30_gram596_left.bind (run row12112Orientation.signs 4 0x8652653272835382) = box12112_30_gram597_run0 :=
  box12112_30_gram597_run0_eq

private def box12112_30_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram597_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram597_left : Option (Grid 12) := box12112_30_gram597_leftRows.map Grid.ofRows
private theorem box12112_30_gram597_left_eq : splitChild? row12112Orientation.signs box12112_30_gram597_run0 0 0 2 3 (69231559370798) false = box12112_30_gram597_left := by decide +kernel

private def box12112_30_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram597_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram597_right : Option (Grid 12) := box12112_30_gram597_rightRows.map Grid.ofRows
private theorem box12112_30_gram597_right_eq : splitChild? row12112Orientation.signs box12112_30_gram597_run0 0 0 2 3 (69231559370798) true = box12112_30_gram597_right := by decide +kernel

private def box12112_30_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram597_left.bind (run row12112Orientation.signs 28 0x825151bab172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132b27676837283b2638163538286322130))).map Grid.toRows)
private def box12112_30_gram598_run0 : Option (Grid 12) := box12112_30_gram598_run0Rows.map Grid.ofRows
private theorem box12112_30_gram598_run0_eq : (box12112_30_gram597_left.bind (run row12112Orientation.signs 28 0x825151bab172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132b27676837283b2638163538286322130)) = box12112_30_gram598_run0 := by decide +kernel

private theorem box12112_30_gram598_run : box12112_30_gram597_left.bind (run row12112Orientation.signs 28 0x825151bab172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132b27676837283b2638163538286322130) = box12112_30_gram598_run0 :=
  box12112_30_gram598_run0_eq

def box12112_30_gram598 : Tree 12 := .close 28 0x825151bab172a152a2b1b1a5a1949183b563b263b372b17293629271b263b3726532813271325132b27676837283b2638163538286322130
private theorem box12112_30_gram598_checked : box12112_30_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram597_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram598_run (by decide +kernel)

private def box12112_30_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram597_right.bind (run row12112Orientation.signs 28 0x6194648164808491918393629286863286908132927190717183706381528052763251325032728391835382936290628132603292712130))).map Grid.toRows)
private def box12112_30_gram599_run0 : Option (Grid 12) := box12112_30_gram599_run0Rows.map Grid.ofRows
private theorem box12112_30_gram599_run0_eq : (box12112_30_gram597_right.bind (run row12112Orientation.signs 28 0x6194648164808491918393629286863286908132927190717183706381528052763251325032728391835382936290628132603292712130)) = box12112_30_gram599_run0 := by decide +kernel

private theorem box12112_30_gram599_run : box12112_30_gram597_right.bind (run row12112Orientation.signs 28 0x6194648164808491918393629286863286908132927190717183706381528052763251325032728391835382936290628132603292712130) = box12112_30_gram599_run0 :=
  box12112_30_gram599_run0_eq

def box12112_30_gram599 : Tree 12 := .close 28 0x6194648164808491918393629286863286908132927190717183706381528052763251325032728391835382936290628132603292712130
private theorem box12112_30_gram599_checked : box12112_30_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram597_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram599_run (by decide +kernel)

def box12112_30_gram597 : Tree 12 := .split 4 0x8652653272835382 2 3 (69231559370798) box12112_30_gram598 box12112_30_gram599
private theorem box12112_30_gram597_checked : box12112_30_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram596_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram597_run box12112_30_gram597_left_eq box12112_30_gram597_right_eq box12112_30_gram598_checked box12112_30_gram599_checked

private def box12112_30_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram596_right.bind (run row12112Orientation.signs 16 0xb863b263b372b263b372b263b376768391828632813271327283816386528152))).map Grid.toRows)
private def box12112_30_gram600_run0 : Option (Grid 12) := box12112_30_gram600_run0Rows.map Grid.ofRows
private theorem box12112_30_gram600_run0_eq : (box12112_30_gram596_right.bind (run row12112Orientation.signs 16 0xb863b263b372b263b372b263b376768391828632813271327283816386528152)) = box12112_30_gram600_run0 := by decide +kernel

private theorem box12112_30_gram600_run : box12112_30_gram596_right.bind (run row12112Orientation.signs 16 0xb863b263b372b263b372b263b376768391828632813271327283816386528152) = box12112_30_gram600_run0 :=
  box12112_30_gram600_run0_eq

private def box12112_30_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram600_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram600_left : Option (Grid 12) := box12112_30_gram600_leftRows.map Grid.ofRows
private theorem box12112_30_gram600_left_eq : splitChild? row12112Orientation.signs box12112_30_gram600_run0 0 0 2 3 (69231559370798) false = box12112_30_gram600_left := by decide +kernel

private def box12112_30_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram600_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram600_right : Option (Grid 12) := box12112_30_gram600_rightRows.map Grid.ofRows
private theorem box12112_30_gram600_right_eq : splitChild? row12112Orientation.signs box12112_30_gram600_run0 0 0 2 3 (69231559370798) true = box12112_30_gram600_right := by decide +kernel

private def box12112_30_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram600_left.bind (run row12112Orientation.signs 8 0x61949184648343818461863281326132))).map Grid.toRows)
private def box12112_30_gram601_run0 : Option (Grid 12) := box12112_30_gram601_run0Rows.map Grid.ofRows
private theorem box12112_30_gram601_run0_eq : (box12112_30_gram600_left.bind (run row12112Orientation.signs 8 0x61949184648343818461863281326132)) = box12112_30_gram601_run0 := by decide +kernel

private theorem box12112_30_gram601_run : box12112_30_gram600_left.bind (run row12112Orientation.signs 8 0x61949184648343818461863281326132) = box12112_30_gram601_run0 :=
  box12112_30_gram601_run0_eq

def box12112_30_gram601 : Tree 12 := .close 8 0x61949184648343818461863281326132
private theorem box12112_30_gram601_checked : box12112_30_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram601_run (by decide +kernel)

private def box12112_30_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram600_right.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab1a5b563b263a182b372b17265327132a251a8b5a1947283b873b563b2636582538291825182b3729362863265328132513292712130))).map Grid.toRows)
private def box12112_30_gram602_run0 : Option (Grid 12) := box12112_30_gram602_run0Rows.map Grid.ofRows
private theorem box12112_30_gram602_run0_eq : (box12112_30_gram600_right.bind (run row12112Orientation.signs 32 0xb1a5a19491838152b13251bab1a5b563b263a182b372b17265327132a251a8b5a1947283b873b563b2636582538291825182b3729362863265328132513292712130)) = box12112_30_gram602_run0 := by decide +kernel

private def box12112_30_gram602_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram602_run0.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_30_gram602_run32 : Option (Grid 12) := box12112_30_gram602_run32Rows.map Grid.ofRows
private theorem box12112_30_gram602_run32_eq : (box12112_30_gram602_run0.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_30_gram602_run32 := by decide +kernel

private theorem box12112_30_gram602_run : box12112_30_gram600_right.bind (run row12112Orientation.signs 33 0xb1a5a19491838152b13251bab1a5b563b263a182b372b17265327132a251a8b5a1947283b873b563b2636582538291825182b3729362863265328132513292712130) = box12112_30_gram602_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a5a19491838152b13251bab1a5b563b263a182b372b17265327132a251a8b5a1947283b873b563b2636582538291825182b3729362863265328132513292712130 box12112_30_gram602_run0_eq (box12112_30_gram602_run32_eq)

def box12112_30_gram602 : Tree 12 := .close 33 0xb1a5a19491838152b13251bab1a5b563b263a182b372b17265327132a251a8b5a1947283b873b563b2636582538291825182b3729362863265328132513292712130
private theorem box12112_30_gram602_checked : box12112_30_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram600_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram602_run (by decide +kernel)

def box12112_30_gram600 : Tree 12 := .split 16 0xb863b263b372b263b372b263b376768391828632813271327283816386528152 2 3 (69231559370798) box12112_30_gram601 box12112_30_gram602
private theorem box12112_30_gram600_checked : box12112_30_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram596_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram600_run box12112_30_gram600_left_eq box12112_30_gram600_right_eq box12112_30_gram601_checked box12112_30_gram602_checked

def box12112_30_gram596 : Tree 12 := .split 4 0x7263b16365326132 2 8 (-108467895340889) box12112_30_gram597 box12112_30_gram600
private theorem box12112_30_gram596_checked : box12112_30_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram595_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram596_run box12112_30_gram596_left_eq box12112_30_gram596_right_eq box12112_30_gram597_checked box12112_30_gram600_checked

private def box12112_30_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram595_right.bind (run row12112Orientation.signs 4 0x7263b16365326132))).map Grid.toRows)
private def box12112_30_gram603_run0 : Option (Grid 12) := box12112_30_gram603_run0Rows.map Grid.ofRows
private theorem box12112_30_gram603_run0_eq : (box12112_30_gram595_right.bind (run row12112Orientation.signs 4 0x7263b16365326132)) = box12112_30_gram603_run0 := by decide +kernel

private theorem box12112_30_gram603_run : box12112_30_gram595_right.bind (run row12112Orientation.signs 4 0x7263b16365326132) = box12112_30_gram603_run0 :=
  box12112_30_gram603_run0_eq

private def box12112_30_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram603_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram603_left : Option (Grid 12) := box12112_30_gram603_leftRows.map Grid.ofRows
private theorem box12112_30_gram603_left_eq : splitChild? row12112Orientation.signs box12112_30_gram603_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram603_left := by decide +kernel

private def box12112_30_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram603_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram603_right : Option (Grid 12) := box12112_30_gram603_rightRows.map Grid.ofRows
private theorem box12112_30_gram603_right_eq : splitChild? row12112Orientation.signs box12112_30_gram603_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram603_right := by decide +kernel

private def box12112_30_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram603_left.bind (run row12112Orientation.signs 4 0x8652653272835382))).map Grid.toRows)
private def box12112_30_gram604_run0 : Option (Grid 12) := box12112_30_gram604_run0Rows.map Grid.ofRows
private theorem box12112_30_gram604_run0_eq : (box12112_30_gram603_left.bind (run row12112Orientation.signs 4 0x8652653272835382)) = box12112_30_gram604_run0 := by decide +kernel

private theorem box12112_30_gram604_run : box12112_30_gram603_left.bind (run row12112Orientation.signs 4 0x8652653272835382) = box12112_30_gram604_run0 :=
  box12112_30_gram604_run0_eq

private def box12112_30_gram604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram604_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram604_left : Option (Grid 12) := box12112_30_gram604_leftRows.map Grid.ofRows
private theorem box12112_30_gram604_left_eq : splitChild? row12112Orientation.signs box12112_30_gram604_run0 0 0 2 3 (69231559370798) false = box12112_30_gram604_left := by decide +kernel

private def box12112_30_gram604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram604_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram604_right : Option (Grid 12) := box12112_30_gram604_rightRows.map Grid.ofRows
private theorem box12112_30_gram604_right_eq : splitChild? row12112Orientation.signs box12112_30_gram604_run0 0 0 2 3 (69231559370798) true = box12112_30_gram604_right := by decide +kernel

private def box12112_30_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram604_left.bind (run row12112Orientation.signs 25 0x51bab1a5a1949183b563b372b17293629271b263b3726532813271325132b276768372839183538293628152863292712130))).map Grid.toRows)
private def box12112_30_gram605_run0 : Option (Grid 12) := box12112_30_gram605_run0Rows.map Grid.ofRows
private theorem box12112_30_gram605_run0_eq : (box12112_30_gram604_left.bind (run row12112Orientation.signs 25 0x51bab1a5a1949183b563b372b17293629271b263b3726532813271325132b276768372839183538293628152863292712130)) = box12112_30_gram605_run0 := by decide +kernel

private theorem box12112_30_gram605_run : box12112_30_gram604_left.bind (run row12112Orientation.signs 25 0x51bab1a5a1949183b563b372b17293629271b263b3726532813271325132b276768372839183538293628152863292712130) = box12112_30_gram605_run0 :=
  box12112_30_gram605_run0_eq

def box12112_30_gram605 : Tree 12 := .close 25 0x51bab1a5a1949183b563b372b17293629271b263b3726532813271325132b276768372839183538293628152863292712130
private theorem box12112_30_gram605_checked : box12112_30_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram604_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram605_run (by decide +kernel)

private def box12112_30_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram604_right.bind (run row12112Orientation.signs 32 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372b263b3727132b276768372835182863281327285a194918393628652815265325132927175217285728391837183538293628152813261325132927175212130))).map Grid.toRows)
private def box12112_30_gram606_run0 : Option (Grid 12) := box12112_30_gram606_run0Rows.map Grid.ofRows
private theorem box12112_30_gram606_run0_eq : (box12112_30_gram604_right.bind (run row12112Orientation.signs 32 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372b263b3727132b276768372835182863281327285a194918393628652815265325132927175217285728391837183538293628152813261325132927175212130)) = box12112_30_gram606_run0 := by decide +kernel

private def box12112_30_gram606_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram606_run0.bind (run row12112Orientation.signs 24 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372))).map Grid.toRows)
private def box12112_30_gram606_run32 : Option (Grid 12) := box12112_30_gram606_run32Rows.map Grid.ofRows
private theorem box12112_30_gram606_run32_eq : (box12112_30_gram606_run0.bind (run row12112Orientation.signs 24 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372)) = box12112_30_gram606_run32 := by decide +kernel

private theorem box12112_30_gram606_run : box12112_30_gram604_right.bind (run row12112Orientation.signs 56 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372b263b3727132b276768372835182863281327285a194918393628652815265325132927175217285728391837183538293628152813261325132927175212130) = box12112_30_gram606_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372b263b3727132b276768372835182863281327285a194918393628652815265325132927175217285728391837183538293628152813261325132927175212130 box12112_30_gram606_run0_eq (box12112_30_gram606_run32_eq)

def box12112_30_gram606 : Tree 12 := .close 56 0xb1a5a154546151baa152a2b1a152a2b1b1a5b563b263b372b172a152a2b1b1a5b563b263b372b172b263b372b263b372b263b3727132b276768372835182863281327285a194918393628652815265325132927175217285728391837183538293628152813261325132927175212130
private theorem box12112_30_gram606_checked : box12112_30_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram604_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram606_run (by decide +kernel)

def box12112_30_gram604 : Tree 12 := .split 4 0x8652653272835382 2 3 (69231559370798) box12112_30_gram605 box12112_30_gram606
private theorem box12112_30_gram604_checked : box12112_30_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram603_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram604_run box12112_30_gram604_left_eq box12112_30_gram604_right_eq box12112_30_gram605_checked box12112_30_gram606_checked

private def box12112_30_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram603_right.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b26365327283816353828652))).map Grid.toRows)
private def box12112_30_gram607_run0 : Option (Grid 12) := box12112_30_gram607_run0Rows.map Grid.ofRows
private theorem box12112_30_gram607_run0_eq : (box12112_30_gram603_right.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b26365327283816353828652)) = box12112_30_gram607_run0 := by decide +kernel

private theorem box12112_30_gram607_run : box12112_30_gram603_right.bind (run row12112Orientation.signs 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b26365327283816353828652) = box12112_30_gram607_run0 :=
  box12112_30_gram607_run0_eq

private def box12112_30_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram607_run0 0 0 2 3 (69231559370798) false).map Grid.toRows)
private def box12112_30_gram607_left : Option (Grid 12) := box12112_30_gram607_leftRows.map Grid.ofRows
private theorem box12112_30_gram607_left_eq : splitChild? row12112Orientation.signs box12112_30_gram607_run0 0 0 2 3 (69231559370798) false = box12112_30_gram607_left := by decide +kernel

private def box12112_30_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram607_run0 0 0 2 3 (69231559370798) true).map Grid.toRows)
private def box12112_30_gram607_right : Option (Grid 12) := box12112_30_gram607_rightRows.map Grid.ofRows
private theorem box12112_30_gram607_right_eq : splitChild? row12112Orientation.signs box12112_30_gram607_run0 0 0 2 3 (69231559370798) true = box12112_30_gram607_right := by decide +kernel

private def box12112_30_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram607_left.bind (run row12112Orientation.signs 24 0x8542428184615461425151ba54969586b1a58465a194b563538291825182b372a15286326532b1328132613251322130))).map Grid.toRows)
private def box12112_30_gram608_run0 : Option (Grid 12) := box12112_30_gram608_run0Rows.map Grid.ofRows
private theorem box12112_30_gram608_run0_eq : (box12112_30_gram607_left.bind (run row12112Orientation.signs 24 0x8542428184615461425151ba54969586b1a58465a194b563538291825182b372a15286326532b1328132613251322130)) = box12112_30_gram608_run0 := by decide +kernel

private theorem box12112_30_gram608_run : box12112_30_gram607_left.bind (run row12112Orientation.signs 24 0x8542428184615461425151ba54969586b1a58465a194b563538291825182b372a15286326532b1328132613251322130) = box12112_30_gram608_run0 :=
  box12112_30_gram608_run0_eq

def box12112_30_gram608 : Tree 12 := .close 24 0x8542428184615461425151ba54969586b1a58465a194b563538291825182b372a15286326532b1328132613251322130
private theorem box12112_30_gram608_checked : box12112_30_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram607_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram608_run (by decide +kernel)

private def box12112_30_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram607_right.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130))).map Grid.toRows)
private def box12112_30_gram609_run0 : Option (Grid 12) := box12112_30_gram609_run0Rows.map Grid.ofRows
private theorem box12112_30_gram609_run0_eq : (box12112_30_gram607_right.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130)) = box12112_30_gram609_run0 := by decide +kernel

private theorem box12112_30_gram609_run : box12112_30_gram607_right.bind (run row12112Orientation.signs 10 0x6194918464834381846191828632813261322130) = box12112_30_gram609_run0 :=
  box12112_30_gram609_run0_eq

def box12112_30_gram609 : Tree 12 := .close 10 0x6194918464834381846191828632813261322130
private theorem box12112_30_gram609_checked : box12112_30_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram609_run (by decide +kernel)

def box12112_30_gram607 : Tree 12 := .split 18 0xa285a8b5b873b563b263b372b263b372b263b372b263b372b26365327283816353828652 2 3 (69231559370798) box12112_30_gram608 box12112_30_gram609
private theorem box12112_30_gram607_checked : box12112_30_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram603_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram607_run box12112_30_gram607_left_eq box12112_30_gram607_right_eq box12112_30_gram608_checked box12112_30_gram609_checked

def box12112_30_gram603 : Tree 12 := .split 4 0x7263b16365326132 2 8 (-108467895340889) box12112_30_gram604 box12112_30_gram607
private theorem box12112_30_gram603_checked : box12112_30_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram595_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram603_run box12112_30_gram603_left_eq box12112_30_gram603_right_eq box12112_30_gram604_checked box12112_30_gram607_checked

def box12112_30_gram595 : Tree 12 := .split 2 0x51322130 3 6 (10076956707081) box12112_30_gram596 box12112_30_gram603
private theorem box12112_30_gram595_checked : box12112_30_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram594_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram595_run box12112_30_gram595_left_eq box12112_30_gram595_right_eq box12112_30_gram596_checked box12112_30_gram603_checked

private def box12112_30_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram594_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_30_gram610_run0 : Option (Grid 12) := box12112_30_gram610_run0Rows.map Grid.ofRows
private theorem box12112_30_gram610_run0_eq : (box12112_30_gram594_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_30_gram610_run0 := by decide +kernel

private theorem box12112_30_gram610_run : box12112_30_gram594_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_30_gram610_run0 :=
  box12112_30_gram610_run0_eq

private def box12112_30_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram610_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram610_left : Option (Grid 12) := box12112_30_gram610_leftRows.map Grid.ofRows
private theorem box12112_30_gram610_left_eq : splitChild? row12112Orientation.signs box12112_30_gram610_run0 0 0 3 6 (10076956707081) false = box12112_30_gram610_left := by decide +kernel

private def box12112_30_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram610_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram610_right : Option (Grid 12) := box12112_30_gram610_rightRows.map Grid.ofRows
private theorem box12112_30_gram610_right_eq : splitChild? row12112Orientation.signs box12112_30_gram610_run0 0 0 3 6 (10076956707081) true = box12112_30_gram610_right := by decide +kernel

private def box12112_30_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram610_left.bind (run row12112Orientation.signs 5 0x86737263936261326032))).map Grid.toRows)
private def box12112_30_gram611_run0 : Option (Grid 12) := box12112_30_gram611_run0Rows.map Grid.ofRows
private theorem box12112_30_gram611_run0_eq : (box12112_30_gram610_left.bind (run row12112Orientation.signs 5 0x86737263936261326032)) = box12112_30_gram611_run0 := by decide +kernel

private theorem box12112_30_gram611_run : box12112_30_gram610_left.bind (run row12112Orientation.signs 5 0x86737263936261326032) = box12112_30_gram611_run0 :=
  box12112_30_gram611_run0_eq

private def box12112_30_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram611_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram611_left : Option (Grid 12) := box12112_30_gram611_leftRows.map Grid.ofRows
private theorem box12112_30_gram611_left_eq : splitChild? row12112Orientation.signs box12112_30_gram611_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram611_left := by decide +kernel

private def box12112_30_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram611_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram611_right : Option (Grid 12) := box12112_30_gram611_rightRows.map Grid.ofRows
private theorem box12112_30_gram611_right_eq : splitChild? row12112Orientation.signs box12112_30_gram611_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram611_right := by decide +kernel

private def box12112_30_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram611_left.bind (run row12112Orientation.signs 32 0x21969286918661946483816384914391927186906198609880969086906591837183816386929582658293829362927190719286918371838163869090719031918370639382936292719286768372839183508286328132))).map Grid.toRows)
private def box12112_30_gram612_run0 : Option (Grid 12) := box12112_30_gram612_run0Rows.map Grid.ofRows
private theorem box12112_30_gram612_run0_eq : (box12112_30_gram611_left.bind (run row12112Orientation.signs 32 0x21969286918661946483816384914391927186906198609880969086906591837183816386929582658293829362927190719286918371838163869090719031918370639382936292719286768372839183508286328132)) = box12112_30_gram612_run0 := by decide +kernel

private def box12112_30_gram612_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram612_run0.bind (run row12112Orientation.signs 12 0x219692869186619464838163849143919271869061986098))).map Grid.toRows)
private def box12112_30_gram612_run32 : Option (Grid 12) := box12112_30_gram612_run32Rows.map Grid.ofRows
private theorem box12112_30_gram612_run32_eq : (box12112_30_gram612_run0.bind (run row12112Orientation.signs 12 0x219692869186619464838163849143919271869061986098)) = box12112_30_gram612_run32 := by decide +kernel

private theorem box12112_30_gram612_run : box12112_30_gram611_left.bind (run row12112Orientation.signs 44 0x21969286918661946483816384914391927186906198609880969086906591837183816386929582658293829362927190719286918371838163869090719031918370639382936292719286768372839183508286328132) = box12112_30_gram612_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x21969286918661946483816384914391927186906198609880969086906591837183816386929582658293829362927190719286918371838163869090719031918370639382936292719286768372839183508286328132 box12112_30_gram612_run0_eq (box12112_30_gram612_run32_eq)

def box12112_30_gram612 : Tree 12 := .close 44 0x21969286918661946483816384914391927186906198609880969086906591837183816386929582658293829362927190719286918371838163869090719031918370639382936292719286768372839183508286328132
private theorem box12112_30_gram612_checked : box12112_30_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram611_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram612_run (by decide +kernel)

private theorem box12112_30_gram613_run : box12112_30_gram611_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram611_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram611_right

private def box12112_30_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram611_right 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram613_left : Option (Grid 12) := box12112_30_gram613_leftRows.map Grid.ofRows
private theorem box12112_30_gram613_left_eq : splitChild? row12112Orientation.signs box12112_30_gram611_right 0 0 2 3 (84973634337677) false = box12112_30_gram613_left := by decide +kernel

private def box12112_30_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram611_right 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram613_right : Option (Grid 12) := box12112_30_gram613_rightRows.map Grid.ofRows
private theorem box12112_30_gram613_right_eq : splitChild? row12112Orientation.signs box12112_30_gram611_right 0 0 2 3 (84973634337677) true = box12112_30_gram613_right := by decide +kernel

private def box12112_30_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram613_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a2519286a1949183b26380635182b37293629062863281329271928686738173b263b372b1627632653271325132703272839183b263538293628152863260322130))).map Grid.toRows)
private def box12112_30_gram614_run0 : Option (Grid 12) := box12112_30_gram614_run0Rows.map Grid.ofRows
private theorem box12112_30_gram614_run0_eq : (box12112_30_gram613_left.bind (run row12112Orientation.signs 32 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a2519286a1949183b26380635182b37293629062863281329271928686738173b263b372b1627632653271325132703272839183b263538293628152863260322130)) = box12112_30_gram614_run0 := by decide +kernel

private def box12112_30_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram614_run0.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a251))).map Grid.toRows)
private def box12112_30_gram614_run32 : Option (Grid 12) := box12112_30_gram614_run32Rows.map Grid.ofRows
private theorem box12112_30_gram614_run32_eq : (box12112_30_gram614_run0.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a251)) = box12112_30_gram614_run32 := by decide +kernel

private theorem box12112_30_gram614_run : box12112_30_gram613_left.bind (run row12112Orientation.signs 56 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a2519286a1949183b26380635182b37293629062863281329271928686738173b263b372b1627632653271325132703272839183b263538293628152863260322130) = box12112_30_gram614_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a2519286a1949183b26380635182b37293629062863281329271928686738173b263b372b1627632653271325132703272839183b263538293628152863260322130 box12112_30_gram614_run0_eq (box12112_30_gram614_run32_eq)

def box12112_30_gram614 : Tree 12 := .close 56 0x21b7b1a5a194b563b263a9826582b3729271a251a8218690a1949183b263a9829082b37293629062803292719071a2519286a1949183b26380635182b37293629062863281329271928686738173b263b372b1627632653271325132703272839183b263538293628152863260322130
private theorem box12112_30_gram614_checked : box12112_30_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram613_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram614_run (by decide +kernel)

private def box12112_30_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram613_right.bind (run row12112Orientation.signs 32 0x619464838491432186909183936290624391927190719286918381639382869093629062927190714251903142109286728391837063936286327632813261325132603292712130))).map Grid.toRows)
private def box12112_30_gram615_run0 : Option (Grid 12) := box12112_30_gram615_run0Rows.map Grid.ofRows
private theorem box12112_30_gram615_run0_eq : (box12112_30_gram613_right.bind (run row12112Orientation.signs 32 0x619464838491432186909183936290624391927190719286918381639382869093629062927190714251903142109286728391837063936286327632813261325132603292712130)) = box12112_30_gram615_run0 := by decide +kernel

private def box12112_30_gram615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram615_run0.bind (run row12112Orientation.signs 4 0x6194648384914321))).map Grid.toRows)
private def box12112_30_gram615_run32 : Option (Grid 12) := box12112_30_gram615_run32Rows.map Grid.ofRows
private theorem box12112_30_gram615_run32_eq : (box12112_30_gram615_run0.bind (run row12112Orientation.signs 4 0x6194648384914321)) = box12112_30_gram615_run32 := by decide +kernel

private theorem box12112_30_gram615_run : box12112_30_gram613_right.bind (run row12112Orientation.signs 36 0x619464838491432186909183936290624391927190719286918381639382869093629062927190714251903142109286728391837063936286327632813261325132603292712130) = box12112_30_gram615_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464838491432186909183936290624391927190719286918381639382869093629062927190714251903142109286728391837063936286327632813261325132603292712130 box12112_30_gram615_run0_eq (box12112_30_gram615_run32_eq)

def box12112_30_gram615 : Tree 12 := .close 36 0x619464838491432186909183936290624391927190719286918381639382869093629062927190714251903142109286728391837063936286327632813261325132603292712130
private theorem box12112_30_gram615_checked : box12112_30_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram613_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram615_run (by decide +kernel)

def box12112_30_gram613 : Tree 12 := .split 0 0x0 2 3 (84973634337677) box12112_30_gram614 box12112_30_gram615
private theorem box12112_30_gram613_checked : box12112_30_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram611_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram613_run box12112_30_gram613_left_eq box12112_30_gram613_right_eq box12112_30_gram614_checked box12112_30_gram615_checked

def box12112_30_gram611 : Tree 12 := .split 5 0x86737263936261326032 2 8 (-108467895340889) box12112_30_gram612 box12112_30_gram613
private theorem box12112_30_gram611_checked : box12112_30_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram611_run box12112_30_gram611_left_eq box12112_30_gram611_right_eq box12112_30_gram612_checked box12112_30_gram613_checked

private def box12112_30_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram610_right.bind (run row12112Orientation.signs 5 0x86737263936290626032))).map Grid.toRows)
private def box12112_30_gram616_run0 : Option (Grid 12) := box12112_30_gram616_run0Rows.map Grid.ofRows
private theorem box12112_30_gram616_run0_eq : (box12112_30_gram610_right.bind (run row12112Orientation.signs 5 0x86737263936290626032)) = box12112_30_gram616_run0 := by decide +kernel

private theorem box12112_30_gram616_run : box12112_30_gram610_right.bind (run row12112Orientation.signs 5 0x86737263936290626032) = box12112_30_gram616_run0 :=
  box12112_30_gram616_run0_eq

private def box12112_30_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram616_run0 0 0 2 8 (-108467895340889) false).map Grid.toRows)
private def box12112_30_gram616_left : Option (Grid 12) := box12112_30_gram616_leftRows.map Grid.ofRows
private theorem box12112_30_gram616_left_eq : splitChild? row12112Orientation.signs box12112_30_gram616_run0 0 0 2 8 (-108467895340889) false = box12112_30_gram616_left := by decide +kernel

private def box12112_30_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram616_run0 0 0 2 8 (-108467895340889) true).map Grid.toRows)
private def box12112_30_gram616_right : Option (Grid 12) := box12112_30_gram616_rightRows.map Grid.ofRows
private theorem box12112_30_gram616_right_eq : splitChild? row12112Orientation.signs box12112_30_gram616_run0 0 0 2 8 (-108467895340889) true = box12112_30_gram616_right := by decide +kernel

private def box12112_30_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram616_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132))).map Grid.toRows)
private def box12112_30_gram617_run0 : Option (Grid 12) := box12112_30_gram617_run0Rows.map Grid.ofRows
private theorem box12112_30_gram617_run0_eq : (box12112_30_gram616_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132)) = box12112_30_gram617_run0 := by decide +kernel

private theorem box12112_30_gram617_run : box12112_30_gram616_left.bind (run row12112Orientation.signs 7 0x9071706376837283918386328132) = box12112_30_gram617_run0 :=
  box12112_30_gram617_run0_eq

private def box12112_30_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram617_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram617_left : Option (Grid 12) := box12112_30_gram617_leftRows.map Grid.ofRows
private theorem box12112_30_gram617_left_eq : splitChild? row12112Orientation.signs box12112_30_gram617_run0 0 0 2 3 (84973634337677) false = box12112_30_gram617_left := by decide +kernel

private def box12112_30_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram617_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram617_right : Option (Grid 12) := box12112_30_gram617_rightRows.map Grid.ofRows
private theorem box12112_30_gram617_right_eq : splitChild? row12112Orientation.signs box12112_30_gram617_run0 0 0 2 3 (84973634337677) true = box12112_30_gram617_right := by decide +kernel

private def box12112_30_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram617_left.bind (run row12112Orientation.signs 32 0x91646491643091838163938293629271403143218690421092869183718381639362906243918690928691838163938292719071425186909183718370639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_30_gram618_run0 : Option (Grid 12) := box12112_30_gram618_run0Rows.map Grid.ofRows
private theorem box12112_30_gram618_run0_eq : (box12112_30_gram617_left.bind (run row12112Orientation.signs 32 0x91646491643091838163938293629271403143218690421092869183718381639362906243918690928691838163938292719071425186909183718370639362906281528632813261325132603292712130)) = box12112_30_gram618_run0 := by decide +kernel

private def box12112_30_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram618_run0.bind (run row12112Orientation.signs 9 0x916464916430918381639382936292714031))).map Grid.toRows)
private def box12112_30_gram618_run32 : Option (Grid 12) := box12112_30_gram618_run32Rows.map Grid.ofRows
private theorem box12112_30_gram618_run32_eq : (box12112_30_gram618_run0.bind (run row12112Orientation.signs 9 0x916464916430918381639382936292714031)) = box12112_30_gram618_run32 := by decide +kernel

private theorem box12112_30_gram618_run : box12112_30_gram617_left.bind (run row12112Orientation.signs 41 0x91646491643091838163938293629271403143218690421092869183718381639362906243918690928691838163938292719071425186909183718370639362906281528632813261325132603292712130) = box12112_30_gram618_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x91646491643091838163938293629271403143218690421092869183718381639362906243918690928691838163938292719071425186909183718370639362906281528632813261325132603292712130 box12112_30_gram618_run0_eq (box12112_30_gram618_run32_eq)

def box12112_30_gram618 : Tree 12 := .close 41 0x91646491643091838163938293629271403143218690421092869183718381639362906243918690928691838163938292719071425186909183718370639362906281528632813261325132603292712130
private theorem box12112_30_gram618_checked : box12112_30_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram617_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram618_run (by decide +kernel)

private def box12112_30_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram617_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130))).map Grid.toRows)
private def box12112_30_gram619_run0 : Option (Grid 12) := box12112_30_gram619_run0Rows.map Grid.ofRows
private theorem box12112_30_gram619_run0_eq : (box12112_30_gram617_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130)) = box12112_30_gram619_run0 := by decide +kernel

private theorem box12112_30_gram619_run : box12112_30_gram617_right.bind (run row12112Orientation.signs 6 0x803282969286863292712130) = box12112_30_gram619_run0 :=
  box12112_30_gram619_run0_eq

def box12112_30_gram619 : Tree 12 := .close 6 0x803282969286863292712130
private theorem box12112_30_gram619_checked : box12112_30_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram617_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram619_run (by decide +kernel)

def box12112_30_gram617 : Tree 12 := .split 7 0x9071706376837283918386328132 2 3 (84973634337677) box12112_30_gram618 box12112_30_gram619
private theorem box12112_30_gram617_checked : box12112_30_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram616_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram617_run box12112_30_gram617_left_eq box12112_30_gram617_right_eq box12112_30_gram618_checked box12112_30_gram619_checked

private def box12112_30_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram616_right.bind (run row12112Orientation.signs 2 0x91838132))).map Grid.toRows)
private def box12112_30_gram620_run0 : Option (Grid 12) := box12112_30_gram620_run0Rows.map Grid.ofRows
private theorem box12112_30_gram620_run0_eq : (box12112_30_gram616_right.bind (run row12112Orientation.signs 2 0x91838132)) = box12112_30_gram620_run0 := by decide +kernel

private theorem box12112_30_gram620_run : box12112_30_gram616_right.bind (run row12112Orientation.signs 2 0x91838132) = box12112_30_gram620_run0 :=
  box12112_30_gram620_run0_eq

private def box12112_30_gram620_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram620_run0 0 0 2 3 (84973634337677) false).map Grid.toRows)
private def box12112_30_gram620_left : Option (Grid 12) := box12112_30_gram620_leftRows.map Grid.ofRows
private theorem box12112_30_gram620_left_eq : splitChild? row12112Orientation.signs box12112_30_gram620_run0 0 0 2 3 (84973634337677) false = box12112_30_gram620_left := by decide +kernel

private def box12112_30_gram620_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram620_run0 0 0 2 3 (84973634337677) true).map Grid.toRows)
private def box12112_30_gram620_right : Option (Grid 12) := box12112_30_gram620_rightRows.map Grid.ofRows
private theorem box12112_30_gram620_right_eq : splitChild? row12112Orientation.signs box12112_30_gram620_run0 0 0 2 3 (84973634337677) true = box12112_30_gram620_right := by decide +kernel

private def box12112_30_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram620_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263b372a8b5b873b863b563b263b372b263b372b2635182b3728632813271327283b16286528152653251327285a19475839183b263538293628132927175212130))).map Grid.toRows)
private def box12112_30_gram621_run0 : Option (Grid 12) := box12112_30_gram621_run0Rows.map Grid.ofRows
private theorem box12112_30_gram621_run0_eq : (box12112_30_gram620_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263b372a8b5b873b863b563b263b372b263b372b2635182b3728632813271327283b16286528152653251327285a19475839183b263538293628132927175212130)) = box12112_30_gram621_run0 := by decide +kernel

private def box12112_30_gram621_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram621_run0.bind (run row12112Orientation.signs 27 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263))).map Grid.toRows)
private def box12112_30_gram621_run32 : Option (Grid 12) := box12112_30_gram621_run32Rows.map Grid.ofRows
private theorem box12112_30_gram621_run32_eq : (box12112_30_gram621_run0.bind (run row12112Orientation.signs 27 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263)) = box12112_30_gram621_run32 := by decide +kernel

private theorem box12112_30_gram621_run : box12112_30_gram620_left.bind (run row12112Orientation.signs 59 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263b372a8b5b873b863b563b263b372b263b372b2635182b3728632813271327283b16286528152653251327285a19475839183b263538293628132927175212130) = box12112_30_gram621_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263b372a8b5b873b863b563b263b372b263b372b2635182b3728632813271327283b16286528152653251327285a19475839183b263538293628132927175212130 box12112_30_gram621_run0_eq (box12112_30_gram621_run32_eq)

def box12112_30_gram621 : Tree 12 := .close 59 0xb1a5a1949183a982815251bab1a5b5a3b563a386a6b3a321b172a352a152a251a3b6a285b372a152a8b5a285b873b563b263b372b263b372a8b5b873b863b563b263b372b263b372b2635182b3728632813271327283b16286528152653251327285a19475839183b263538293628132927175212130
private theorem box12112_30_gram621_checked : box12112_30_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram620_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram621_run (by decide +kernel)

private def box12112_30_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram620_right.bind (run row12112Orientation.signs 32 0x61946430403143214391918381639382936292718690421092869183718381638063869093629062907192869183718381638063936286909062907192869183718381639362869092869071869070637632907142517283918370639362906286327632813261325132603292712130))).map Grid.toRows)
private def box12112_30_gram622_run0 : Option (Grid 12) := box12112_30_gram622_run0Rows.map Grid.ofRows
private theorem box12112_30_gram622_run0_eq : (box12112_30_gram620_right.bind (run row12112Orientation.signs 32 0x61946430403143214391918381639382936292718690421092869183718381638063869093629062907192869183718381638063936286909062907192869183718381639362869092869071869070637632907142517283918370639362906286327632813261325132603292712130)) = box12112_30_gram622_run0 := by decide +kernel

private def box12112_30_gram622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram622_run0.bind (run row12112Orientation.signs 24 0x619464304031432143919183816393829362927186904210928691837183816380638690936290629071928691837183))).map Grid.toRows)
private def box12112_30_gram622_run32 : Option (Grid 12) := box12112_30_gram622_run32Rows.map Grid.ofRows
private theorem box12112_30_gram622_run32_eq : (box12112_30_gram622_run0.bind (run row12112Orientation.signs 24 0x619464304031432143919183816393829362927186904210928691837183816380638690936290629071928691837183)) = box12112_30_gram622_run32 := by decide +kernel

private theorem box12112_30_gram622_run : box12112_30_gram620_right.bind (run row12112Orientation.signs 56 0x61946430403143214391918381639382936292718690421092869183718381638063869093629062907192869183718381638063936286909062907192869183718381639362869092869071869070637632907142517283918370639362906286327632813261325132603292712130) = box12112_30_gram622_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0x61946430403143214391918381639382936292718690421092869183718381638063869093629062907192869183718381638063936286909062907192869183718381639362869092869071869070637632907142517283918370639362906286327632813261325132603292712130 box12112_30_gram622_run0_eq (box12112_30_gram622_run32_eq)

def box12112_30_gram622 : Tree 12 := .close 56 0x61946430403143214391918381639382936292718690421092869183718381638063869093629062907192869183718381638063936286909062907192869183718381639362869092869071869070637632907142517283918370639362906286327632813261325132603292712130
private theorem box12112_30_gram622_checked : box12112_30_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram620_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram622_run (by decide +kernel)

def box12112_30_gram620 : Tree 12 := .split 2 0x91838132 2 3 (84973634337677) box12112_30_gram621 box12112_30_gram622
private theorem box12112_30_gram620_checked : box12112_30_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram616_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram620_run box12112_30_gram620_left_eq box12112_30_gram620_right_eq box12112_30_gram621_checked box12112_30_gram622_checked

def box12112_30_gram616 : Tree 12 := .split 5 0x86737263936290626032 2 8 (-108467895340889) box12112_30_gram617 box12112_30_gram620
private theorem box12112_30_gram616_checked : box12112_30_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram616_run box12112_30_gram616_left_eq box12112_30_gram616_right_eq box12112_30_gram617_checked box12112_30_gram620_checked

def box12112_30_gram610 : Tree 12 := .split 4 0x9271728351322130 3 6 (10076956707081) box12112_30_gram611 box12112_30_gram616
private theorem box12112_30_gram610_checked : box12112_30_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram594_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram610_run box12112_30_gram610_left_eq box12112_30_gram610_right_eq box12112_30_gram611_checked box12112_30_gram616_checked

def box12112_30_gram594 : Tree 12 := .split 0 0x0 2 3 (77102596854238) box12112_30_gram595 box12112_30_gram610
theorem box12112_30_gram594_checked : box12112_30_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram593_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram594_run box12112_30_gram594_left_eq box12112_30_gram594_right_eq box12112_30_gram595_checked box12112_30_gram610_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
