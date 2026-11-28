module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram471_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213061203210425372302130))).map Grid.toRows)
private def box12112_9_gram511_run0 : Option (Grid 12) := box12112_9_gram511_run0Rows.map Grid.ofRows
private theorem box12112_9_gram511_run0_eq : (box12112_9_gram471_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213061203210425372302130)) = box12112_9_gram511_run0 := by decide +kernel

private theorem box12112_9_gram511_run : box12112_9_gram471_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213061203210425372302130) = box12112_9_gram511_run0 :=
  box12112_9_gram511_run0_eq

private def box12112_9_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram511_run0 0 0 3 6 (61209304010476) false).map Grid.toRows)
private def box12112_9_gram511_left : Option (Grid 12) := box12112_9_gram511_leftRows.map Grid.ofRows
private theorem box12112_9_gram511_left_eq : splitChild? row12112Orientation.signs box12112_9_gram511_run0 0 0 3 6 (61209304010476) false = box12112_9_gram511_left := by decide +kernel

private def box12112_9_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram511_run0 0 0 3 6 (61209304010476) true).map Grid.toRows)
private def box12112_9_gram511_right : Option (Grid 12) := box12112_9_gram511_rightRows.map Grid.ofRows
private theorem box12112_9_gram511_right_eq : splitChild? row12112Orientation.signs box12112_9_gram511_run0 0 0 3 6 (61209304010476) true = box12112_9_gram511_right := by decide +kernel

private def box12112_9_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram511_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032))).map Grid.toRows)
private def box12112_9_gram512_run0 : Option (Grid 12) := box12112_9_gram512_run0Rows.map Grid.ofRows
private theorem box12112_9_gram512_run0_eq : (box12112_9_gram511_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032)) = box12112_9_gram512_run0 := by decide +kernel

private theorem box12112_9_gram512_run : box12112_9_gram511_left.bind (run row12112Orientation.signs 6 0x513251205063865265326032) = box12112_9_gram512_run0 :=
  box12112_9_gram512_run0_eq

private def box12112_9_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram512_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram512_left : Option (Grid 12) := box12112_9_gram512_leftRows.map Grid.ofRows
private theorem box12112_9_gram512_left_eq : splitChild? row12112Orientation.signs box12112_9_gram512_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram512_left := by decide +kernel

private def box12112_9_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram512_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram512_right : Option (Grid 12) := box12112_9_gram512_rightRows.map Grid.ofRows
private theorem box12112_9_gram512_right_eq : splitChild? row12112Orientation.signs box12112_9_gram512_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram512_right := by decide +kernel

private def box12112_9_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram512_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_9_gram513_run0 : Option (Grid 12) := box12112_9_gram513_run0Rows.map Grid.ofRows
private theorem box12112_9_gram513_run0_eq : (box12112_9_gram512_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_9_gram513_run0 := by decide +kernel

private theorem box12112_9_gram513_run : box12112_9_gram512_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_9_gram513_run0 :=
  box12112_9_gram513_run0_eq

private def box12112_9_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram513_run0 0 0 3 6 (37138344233359) false).map Grid.toRows)
private def box12112_9_gram513_left : Option (Grid 12) := box12112_9_gram513_leftRows.map Grid.ofRows
private theorem box12112_9_gram513_left_eq : splitChild? row12112Orientation.signs box12112_9_gram513_run0 0 0 3 6 (37138344233359) false = box12112_9_gram513_left := by decide +kernel

private def box12112_9_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram513_run0 0 0 3 6 (37138344233359) true).map Grid.toRows)
private def box12112_9_gram513_right : Option (Grid 12) := box12112_9_gram513_rightRows.map Grid.ofRows
private theorem box12112_9_gram513_right_eq : splitChild? row12112Orientation.signs box12112_9_gram513_run0 0 0 3 6 (37138344233359) true = box12112_9_gram513_right := by decide +kernel

private def box12112_9_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram513_left.bind (run row12112Orientation.signs 3 0xb263b1626130))).map Grid.toRows)
private def box12112_9_gram514_run0 : Option (Grid 12) := box12112_9_gram514_run0Rows.map Grid.ofRows
private theorem box12112_9_gram514_run0_eq : (box12112_9_gram513_left.bind (run row12112Orientation.signs 3 0xb263b1626130)) = box12112_9_gram514_run0 := by decide +kernel

private theorem box12112_9_gram514_run : box12112_9_gram513_left.bind (run row12112Orientation.signs 3 0xb263b1626130) = box12112_9_gram514_run0 :=
  box12112_9_gram514_run0_eq

private def box12112_9_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram514_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram514_left : Option (Grid 12) := box12112_9_gram514_leftRows.map Grid.ofRows
private theorem box12112_9_gram514_left_eq : splitChild? row12112Orientation.signs box12112_9_gram514_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram514_left := by decide +kernel

private def box12112_9_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram514_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram514_right : Option (Grid 12) := box12112_9_gram514_rightRows.map Grid.ofRows
private theorem box12112_9_gram514_right_eq : splitChild? row12112Orientation.signs box12112_9_gram514_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram514_right := by decide +kernel

private def box12112_9_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram514_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_9_gram515_run0 : Option (Grid 12) := box12112_9_gram515_run0Rows.map Grid.ofRows
private theorem box12112_9_gram515_run0_eq : (box12112_9_gram514_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_9_gram515_run0 := by decide +kernel

private theorem box12112_9_gram515_run : box12112_9_gram514_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_9_gram515_run0 :=
  box12112_9_gram515_run0_eq

private def box12112_9_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram515_run0 0 0 3 6 (25102864344801) false).map Grid.toRows)
private def box12112_9_gram515_left : Option (Grid 12) := box12112_9_gram515_leftRows.map Grid.ofRows
private theorem box12112_9_gram515_left_eq : splitChild? row12112Orientation.signs box12112_9_gram515_run0 0 0 3 6 (25102864344801) false = box12112_9_gram515_left := by decide +kernel

private def box12112_9_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram515_run0 0 0 3 6 (25102864344801) true).map Grid.toRows)
private def box12112_9_gram515_right : Option (Grid 12) := box12112_9_gram515_rightRows.map Grid.ofRows
private theorem box12112_9_gram515_right_eq : splitChild? row12112Orientation.signs box12112_9_gram515_run0 0 0 3 6 (25102864344801) true = box12112_9_gram515_right := by decide +kernel

private def box12112_9_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram515_left.bind (run row12112Orientation.signs 23 0xb26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032))).map Grid.toRows)
private def box12112_9_gram516_run0 : Option (Grid 12) := box12112_9_gram516_run0Rows.map Grid.ofRows
private theorem box12112_9_gram516_run0_eq : (box12112_9_gram515_left.bind (run row12112Orientation.signs 23 0xb26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032)) = box12112_9_gram516_run0 := by decide +kernel

private theorem box12112_9_gram516_run : box12112_9_gram515_left.bind (run row12112Orientation.signs 23 0xb26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032) = box12112_9_gram516_run0 :=
  box12112_9_gram516_run0_eq

private def box12112_9_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram516_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram516_left : Option (Grid 12) := box12112_9_gram516_leftRows.map Grid.ofRows
private theorem box12112_9_gram516_left_eq : splitChild? row12112Orientation.signs box12112_9_gram516_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram516_left := by decide +kernel

private def box12112_9_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram516_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram516_right : Option (Grid 12) := box12112_9_gram516_rightRows.map Grid.ofRows
private theorem box12112_9_gram516_right_eq : splitChild? row12112Orientation.signs box12112_9_gram516_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram516_right := by decide +kernel

private def box12112_9_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram516_left.bind (run row12112Orientation.signs 32 0x91646483846364536582849143918690539854969086819391838163869295826582938290829562936292719071902192867283918371838632813286908130))).map Grid.toRows)
private def box12112_9_gram517_run0 : Option (Grid 12) := box12112_9_gram517_run0Rows.map Grid.ofRows
private theorem box12112_9_gram517_run0_eq : (box12112_9_gram516_left.bind (run row12112Orientation.signs 32 0x91646483846364536582849143918690539854969086819391838163869295826582938290829562936292719071902192867283918371838632813286908130)) = box12112_9_gram517_run0 := by decide +kernel

private theorem box12112_9_gram517_run : box12112_9_gram516_left.bind (run row12112Orientation.signs 32 0x91646483846364536582849143918690539854969086819391838163869295826582938290829562936292719071902192867283918371838632813286908130) = box12112_9_gram517_run0 :=
  box12112_9_gram517_run0_eq

def box12112_9_gram517 : Tree 12 := .close 32 0x91646483846364536582849143918690539854969086819391838163869295826582938290829562936292719071902192867283918371838632813286908130
private theorem box12112_9_gram517_checked : box12112_9_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram516_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram517_run (by decide +kernel)

private def box12112_9_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram516_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372a19472837183b2636582538291825182b372863281328130))).map Grid.toRows)
private def box12112_9_gram518_run0 : Option (Grid 12) := box12112_9_gram518_run0Rows.map Grid.ofRows
private theorem box12112_9_gram518_run0_eq : (box12112_9_gram516_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372a19472837183b2636582538291825182b372863281328130)) = box12112_9_gram518_run0 := by decide +kernel

private theorem box12112_9_gram518_run : box12112_9_gram516_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b263b372a19472837183b2636582538291825182b372863281328130) = box12112_9_gram518_run0 :=
  box12112_9_gram518_run0_eq

def box12112_9_gram518 : Tree 12 := .close 17 0x21b7b1a5b563b263b372a19472837183b2636582538291825182b372863281328130
private theorem box12112_9_gram518_checked : box12112_9_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram516_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram518_run (by decide +kernel)

def box12112_9_gram516 : Tree 12 := .split 23 0xb26372638063b3767683869080638690806390718690706390717683918370639362906286327632653261326032 2 8 (-100340092529788) box12112_9_gram517 box12112_9_gram518
private theorem box12112_9_gram516_checked : box12112_9_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram515_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram516_run box12112_9_gram516_left_eq box12112_9_gram516_right_eq box12112_9_gram517_checked box12112_9_gram518_checked

private def box12112_9_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram515_right.bind (run row12112Orientation.signs 32 0xb26372638063b3727683b2637263b372713286907683b263b372b26372638063b37286907683b26372638063b37286907683b2638063b3728690b26372638063b3767683869080638690907170637683918393629062653261326032))).map Grid.toRows)
private def box12112_9_gram519_run0 : Option (Grid 12) := box12112_9_gram519_run0Rows.map Grid.ofRows
private theorem box12112_9_gram519_run0_eq : (box12112_9_gram515_right.bind (run row12112Orientation.signs 32 0xb26372638063b3727683b2637263b372713286907683b263b372b26372638063b37286907683b26372638063b37286907683b2638063b3728690b26372638063b3767683869080638690907170637683918393629062653261326032)) = box12112_9_gram519_run0 := by decide +kernel

private def box12112_9_gram519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram519_run0.bind (run row12112Orientation.signs 14 0xb26372638063b3727683b2637263b372713286907683b263b372b263))).map Grid.toRows)
private def box12112_9_gram519_run32 : Option (Grid 12) := box12112_9_gram519_run32Rows.map Grid.ofRows
private theorem box12112_9_gram519_run32_eq : (box12112_9_gram519_run0.bind (run row12112Orientation.signs 14 0xb26372638063b3727683b2637263b372713286907683b263b372b263)) = box12112_9_gram519_run32 := by decide +kernel

private theorem box12112_9_gram519_run : box12112_9_gram515_right.bind (run row12112Orientation.signs 46 0xb26372638063b3727683b2637263b372713286907683b263b372b26372638063b37286907683b26372638063b37286907683b2638063b3728690b26372638063b3767683869080638690907170637683918393629062653261326032) = box12112_9_gram519_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb26372638063b3727683b2637263b372713286907683b263b372b26372638063b37286907683b26372638063b37286907683b2638063b3728690b26372638063b3767683869080638690907170637683918393629062653261326032 box12112_9_gram519_run0_eq (box12112_9_gram519_run32_eq)

private def box12112_9_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram519_run32 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram519_left : Option (Grid 12) := box12112_9_gram519_leftRows.map Grid.ofRows
private theorem box12112_9_gram519_left_eq : splitChild? row12112Orientation.signs box12112_9_gram519_run32 0 0 2 8 (-100340092529788) false = box12112_9_gram519_left := by decide +kernel

private def box12112_9_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram519_run32 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram519_right : Option (Grid 12) := box12112_9_gram519_rightRows.map Grid.ofRows
private theorem box12112_9_gram519_right_eq : splitChild? row12112Orientation.signs box12112_9_gram519_run32 0 0 2 8 (-100340092529788) true = box12112_9_gram519_right := by decide +kernel

private def box12112_9_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram519_left.bind (run row12112Orientation.signs 32 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b3724031869064307683b2638063b372439190714031869091837183b2637063b3729362439192719071813076837283918371838063936286328132927186908130))).map Grid.toRows)
private def box12112_9_gram520_run0 : Option (Grid 12) := box12112_9_gram520_run0Rows.map Grid.ofRows
private theorem box12112_9_gram520_run0_eq : (box12112_9_gram519_left.bind (run row12112Orientation.signs 32 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b3724031869064307683b2638063b372439190714031869091837183b2637063b3729362439192719071813076837283918371838063936286328132927186908130)) = box12112_9_gram520_run0 := by decide +kernel

private def box12112_9_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram520_run0.bind (run row12112Orientation.signs 20 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b372))).map Grid.toRows)
private def box12112_9_gram520_run32 : Option (Grid 12) := box12112_9_gram520_run32Rows.map Grid.ofRows
private theorem box12112_9_gram520_run32_eq : (box12112_9_gram520_run0.bind (run row12112Orientation.signs 20 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b372)) = box12112_9_gram520_run32 := by decide +kernel

private theorem box12112_9_gram520_run : box12112_9_gram519_left.bind (run row12112Orientation.signs 52 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b3724031869064307683b2638063b372439190714031869091837183b2637063b3729362439192719071813076837283918371838063936286328132927186908130) = box12112_9_gram520_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b3724031869064307683b2638063b372439190714031869091837183b2637063b3729362439192719071813076837283918371838063936286328132927186908130 box12112_9_gram520_run0_eq (box12112_9_gram520_run32_eq)

def box12112_9_gram520 : Tree 12 := .close 52 0x42b34293b263426343b2b3729362b432643292613261632143214210429692866194b2637263b3724031869064307683b2638063b372439190714031869091837183b2637063b3729362439192719071813076837283918371838063936286328132927186908130
private theorem box12112_9_gram520_checked : box12112_9_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram519_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram520_run (by decide +kernel)

private def box12112_9_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram519_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328130))).map Grid.toRows)
private def box12112_9_gram521_run0 : Option (Grid 12) := box12112_9_gram521_run0Rows.map Grid.ofRows
private theorem box12112_9_gram521_run0_eq : (box12112_9_gram519_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328130)) = box12112_9_gram521_run0 := by decide +kernel

private theorem box12112_9_gram521_run : box12112_9_gram519_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328130) = box12112_9_gram521_run0 :=
  box12112_9_gram521_run0_eq

def box12112_9_gram521 : Tree 12 := .close 15 0x21b7b1a5a19472837183b563b2636582538291825182b372863281328130
private theorem box12112_9_gram521_checked : box12112_9_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram519_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram521_run (by decide +kernel)

def box12112_9_gram519 : Tree 12 := .split 46 0xb26372638063b3727683b2637263b372713286907683b263b372b26372638063b37286907683b26372638063b37286907683b2638063b3728690b26372638063b3767683869080638690907170637683918393629062653261326032 2 8 (-100340092529788) box12112_9_gram520 box12112_9_gram521
private theorem box12112_9_gram519_checked : box12112_9_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram519_run box12112_9_gram519_left_eq box12112_9_gram519_right_eq box12112_9_gram520_checked box12112_9_gram521_checked

def box12112_9_gram515 : Tree 12 := .split 2 0x72838132 3 6 (25102864344801) box12112_9_gram516 box12112_9_gram519
private theorem box12112_9_gram515_checked : box12112_9_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram515_run box12112_9_gram515_left_eq box12112_9_gram515_right_eq box12112_9_gram516_checked box12112_9_gram519_checked

private def box12112_9_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram514_right.bind (run row12112Orientation.signs 32 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b8326532b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8639182b387b873b8638063b37286328673b263b37276324285728351828132))).map Grid.toRows)
private def box12112_9_gram522_run0 : Option (Grid 12) := box12112_9_gram522_run0Rows.map Grid.ofRows
private theorem box12112_9_gram522_run0_eq : (box12112_9_gram514_right.bind (run row12112Orientation.signs 32 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b8326532b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8639182b387b873b8638063b37286328673b263b37276324285728351828132)) = box12112_9_gram522_run0 := by decide +kernel

private def box12112_9_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram522_run0.bind (run row12112Orientation.signs 13 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b832))).map Grid.toRows)
private def box12112_9_gram522_run32 : Option (Grid 12) := box12112_9_gram522_run32Rows.map Grid.ofRows
private theorem box12112_9_gram522_run32_eq : (box12112_9_gram522_run0.bind (run row12112Orientation.signs 13 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b832)) = box12112_9_gram522_run32 := by decide +kernel

private theorem box12112_9_gram522_run : box12112_9_gram514_right.bind (run row12112Orientation.signs 45 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b8326532b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8639182b387b873b8638063b37286328673b263b37276324285728351828132) = box12112_9_gram522_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b8326532b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8639182b387b873b8638063b37286328673b263b37276324285728351828132 box12112_9_gram522_run0_eq (box12112_9_gram522_run32_eq)

def box12112_9_gram522 : Tree 12 := .close 45 0x6194648091a4a15240814031a2b8a8b5b873b563b26343b2b8326532b3875386b873b263b8326532b3875386b873b863b2636532b3875386b873b8639182b387b873b8638063b37286328673b263b37276324285728351828132
private theorem box12112_9_gram522_checked : box12112_9_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram514_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram522_run (by decide +kernel)

def box12112_9_gram514 : Tree 12 := .split 3 0xb263b1626130 2 8 (-88640651402745) box12112_9_gram515 box12112_9_gram522
private theorem box12112_9_gram514_checked : box12112_9_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram514_run box12112_9_gram514_left_eq box12112_9_gram514_right_eq box12112_9_gram515_checked box12112_9_gram522_checked

private def box12112_9_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram513_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130))).map Grid.toRows)
private def box12112_9_gram523_run0 : Option (Grid 12) := box12112_9_gram523_run0Rows.map Grid.ofRows
private theorem box12112_9_gram523_run0_eq : (box12112_9_gram513_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130)) = box12112_9_gram523_run0 := by decide +kernel

private theorem box12112_9_gram523_run : box12112_9_gram513_right.bind (run row12112Orientation.signs 6 0xb1609163b063936265326130) = box12112_9_gram523_run0 :=
  box12112_9_gram523_run0_eq

private def box12112_9_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram523_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram523_left : Option (Grid 12) := box12112_9_gram523_leftRows.map Grid.ofRows
private theorem box12112_9_gram523_left_eq : splitChild? row12112Orientation.signs box12112_9_gram523_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram523_left := by decide +kernel

private def box12112_9_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram523_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram523_right : Option (Grid 12) := box12112_9_gram523_rightRows.map Grid.ofRows
private theorem box12112_9_gram523_right_eq : splitChild? row12112Orientation.signs box12112_9_gram523_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram523_right := by decide +kernel

private def box12112_9_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram523_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_9_gram524_run0 : Option (Grid 12) := box12112_9_gram524_run0Rows.map Grid.ofRows
private theorem box12112_9_gram524_run0_eq : (box12112_9_gram523_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_9_gram524_run0 := by decide +kernel

private theorem box12112_9_gram524_run : box12112_9_gram523_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_9_gram524_run0 :=
  box12112_9_gram524_run0_eq

private def box12112_9_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram524_run0 0 0 3 6 (49173824121917) false).map Grid.toRows)
private def box12112_9_gram524_left : Option (Grid 12) := box12112_9_gram524_leftRows.map Grid.ofRows
private theorem box12112_9_gram524_left_eq : splitChild? row12112Orientation.signs box12112_9_gram524_run0 0 0 3 6 (49173824121917) false = box12112_9_gram524_left := by decide +kernel

private def box12112_9_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram524_run0 0 0 3 6 (49173824121917) true).map Grid.toRows)
private def box12112_9_gram524_right : Option (Grid 12) := box12112_9_gram524_rightRows.map Grid.ofRows
private theorem box12112_9_gram524_right_eq : splitChild? row12112Orientation.signs box12112_9_gram524_run0 0 0 3 6 (49173824121917) true = box12112_9_gram524_right := by decide +kernel

private def box12112_9_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram524_left.bind (run row12112Orientation.signs 32 0xb2637063b372b26372638063b3727683b2637263b37286907683b2638063b372b263b3728690b26372638063b37676838690806386909071706376839162906261326032))).map Grid.toRows)
private def box12112_9_gram525_run0 : Option (Grid 12) := box12112_9_gram525_run0Rows.map Grid.ofRows
private theorem box12112_9_gram525_run0_eq : (box12112_9_gram524_left.bind (run row12112Orientation.signs 32 0xb2637063b372b26372638063b3727683b2637263b37286907683b2638063b372b263b3728690b26372638063b37676838690806386909071706376839162906261326032)) = box12112_9_gram525_run0 := by decide +kernel

private def box12112_9_gram525_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram525_run0.bind (run row12112Orientation.signs 2 0xb2637063))).map Grid.toRows)
private def box12112_9_gram525_run32 : Option (Grid 12) := box12112_9_gram525_run32Rows.map Grid.ofRows
private theorem box12112_9_gram525_run32_eq : (box12112_9_gram525_run0.bind (run row12112Orientation.signs 2 0xb2637063)) = box12112_9_gram525_run32 := by decide +kernel

private theorem box12112_9_gram525_run : box12112_9_gram524_left.bind (run row12112Orientation.signs 34 0xb2637063b372b26372638063b3727683b2637263b37286907683b2638063b372b263b3728690b26372638063b37676838690806386909071706376839162906261326032) = box12112_9_gram525_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb2637063b372b26372638063b3727683b2637263b37286907683b2638063b372b263b3728690b26372638063b37676838690806386909071706376839162906261326032 box12112_9_gram525_run0_eq (box12112_9_gram525_run32_eq)

private def box12112_9_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram525_run32 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram525_left : Option (Grid 12) := box12112_9_gram525_leftRows.map Grid.ofRows
private theorem box12112_9_gram525_left_eq : splitChild? row12112Orientation.signs box12112_9_gram525_run32 0 0 2 8 (-100340092529788) false = box12112_9_gram525_left := by decide +kernel

private def box12112_9_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram525_run32 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram525_right : Option (Grid 12) := box12112_9_gram525_rightRows.map Grid.ofRows
private theorem box12112_9_gram525_right_eq : splitChild? row12112Orientation.signs box12112_9_gram525_run32 0 0 2 8 (-100340092529788) true = box12112_9_gram525_right := by decide +kernel

private def box12112_9_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram525_left.bind (run row12112Orientation.signs 25 0xb241b4214210b1a4b2634063b372b172b4324031432142104296b263b3726480b263b37240314391a1947283918393628132))).map Grid.toRows)
private def box12112_9_gram526_run0 : Option (Grid 12) := box12112_9_gram526_run0Rows.map Grid.ofRows
private theorem box12112_9_gram526_run0_eq : (box12112_9_gram525_left.bind (run row12112Orientation.signs 25 0xb241b4214210b1a4b2634063b372b172b4324031432142104296b263b3726480b263b37240314391a1947283918393628132)) = box12112_9_gram526_run0 := by decide +kernel

private theorem box12112_9_gram526_run : box12112_9_gram525_left.bind (run row12112Orientation.signs 25 0xb241b4214210b1a4b2634063b372b172b4324031432142104296b263b3726480b263b37240314391a1947283918393628132) = box12112_9_gram526_run0 :=
  box12112_9_gram526_run0_eq

def box12112_9_gram526 : Tree 12 := .close 25 0xb241b4214210b1a4b2634063b372b172b4324031432142104296b263b3726480b263b37240314391a1947283918393628132
private theorem box12112_9_gram526_checked : box12112_9_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram526_run (by decide +kernel)

private def box12112_9_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram525_right.bind (run row12112Orientation.signs 17 0xb1a5a194b56391825182b372b17265328132713281307283b2635382b37280327280))).map Grid.toRows)
private def box12112_9_gram527_run0 : Option (Grid 12) := box12112_9_gram527_run0Rows.map Grid.ofRows
private theorem box12112_9_gram527_run0_eq : (box12112_9_gram525_right.bind (run row12112Orientation.signs 17 0xb1a5a194b56391825182b372b17265328132713281307283b2635382b37280327280)) = box12112_9_gram527_run0 := by decide +kernel

private theorem box12112_9_gram527_run : box12112_9_gram525_right.bind (run row12112Orientation.signs 17 0xb1a5a194b56391825182b372b17265328132713281307283b2635382b37280327280) = box12112_9_gram527_run0 :=
  box12112_9_gram527_run0_eq

def box12112_9_gram527 : Tree 12 := .close 17 0xb1a5a194b56391825182b372b17265328132713281307283b2635382b37280327280
private theorem box12112_9_gram527_checked : box12112_9_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram525_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram527_run (by decide +kernel)

def box12112_9_gram525 : Tree 12 := .split 34 0xb2637063b372b26372638063b3727683b2637263b37286907683b2638063b372b263b3728690b26372638063b37676838690806386909071706376839162906261326032 2 8 (-100340092529788) box12112_9_gram526 box12112_9_gram527
private theorem box12112_9_gram525_checked : box12112_9_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram525_run box12112_9_gram525_left_eq box12112_9_gram525_right_eq box12112_9_gram526_checked box12112_9_gram527_checked

private def box12112_9_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram524_right.bind (run row12112Orientation.signs 12 0x403143919071706393629271a19476839162906261326032))).map Grid.toRows)
private def box12112_9_gram528_run0 : Option (Grid 12) := box12112_9_gram528_run0Rows.map Grid.ofRows
private theorem box12112_9_gram528_run0_eq : (box12112_9_gram524_right.bind (run row12112Orientation.signs 12 0x403143919071706393629271a19476839162906261326032)) = box12112_9_gram528_run0 := by decide +kernel

private theorem box12112_9_gram528_run : box12112_9_gram524_right.bind (run row12112Orientation.signs 12 0x403143919071706393629271a19476839162906261326032) = box12112_9_gram528_run0 :=
  box12112_9_gram528_run0_eq

private def box12112_9_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram528_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram528_left : Option (Grid 12) := box12112_9_gram528_leftRows.map Grid.ofRows
private theorem box12112_9_gram528_left_eq : splitChild? row12112Orientation.signs box12112_9_gram528_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram528_left := by decide +kernel

private def box12112_9_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram528_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram528_right : Option (Grid 12) := box12112_9_gram528_rightRows.map Grid.ofRows
private theorem box12112_9_gram528_right_eq : splitChild? row12112Orientation.signs box12112_9_gram528_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram528_right := by decide +kernel

private def box12112_9_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram528_left.bind (run row12112Orientation.signs 13 0x6194643043214296439164808063936292718690728380638690))).map Grid.toRows)
private def box12112_9_gram529_run0 : Option (Grid 12) := box12112_9_gram529_run0Rows.map Grid.ofRows
private theorem box12112_9_gram529_run0_eq : (box12112_9_gram528_left.bind (run row12112Orientation.signs 13 0x6194643043214296439164808063936292718690728380638690)) = box12112_9_gram529_run0 := by decide +kernel

private theorem box12112_9_gram529_run : box12112_9_gram528_left.bind (run row12112Orientation.signs 13 0x6194643043214296439164808063936292718690728380638690) = box12112_9_gram529_run0 :=
  box12112_9_gram529_run0_eq

def box12112_9_gram529 : Tree 12 := .close 13 0x6194643043214296439164808063936292718690728380638690
private theorem box12112_9_gram529_checked : box12112_9_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram528_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram529_run (by decide +kernel)

private def box12112_9_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram528_right.bind (run row12112Orientation.signs 19 0x71b6b1a561947183b5635182b132813264808130b3767683b263806384536582538286328690))).map Grid.toRows)
private def box12112_9_gram530_run0 : Option (Grid 12) := box12112_9_gram530_run0Rows.map Grid.ofRows
private theorem box12112_9_gram530_run0_eq : (box12112_9_gram528_right.bind (run row12112Orientation.signs 19 0x71b6b1a561947183b5635182b132813264808130b3767683b263806384536582538286328690)) = box12112_9_gram530_run0 := by decide +kernel

private theorem box12112_9_gram530_run : box12112_9_gram528_right.bind (run row12112Orientation.signs 19 0x71b6b1a561947183b5635182b132813264808130b3767683b263806384536582538286328690) = box12112_9_gram530_run0 :=
  box12112_9_gram530_run0_eq

def box12112_9_gram530 : Tree 12 := .close 19 0x71b6b1a561947183b5635182b132813264808130b3767683b263806384536582538286328690
private theorem box12112_9_gram530_checked : box12112_9_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram528_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram530_run (by decide +kernel)

def box12112_9_gram528 : Tree 12 := .split 12 0x403143919071706393629271a19476839162906261326032 2 8 (-100340092529788) box12112_9_gram529 box12112_9_gram530
private theorem box12112_9_gram528_checked : box12112_9_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram528_run box12112_9_gram528_left_eq box12112_9_gram528_right_eq box12112_9_gram529_checked box12112_9_gram530_checked

def box12112_9_gram524 : Tree 12 := .split 2 0x92717283 3 6 (49173824121917) box12112_9_gram525 box12112_9_gram528
private theorem box12112_9_gram524_checked : box12112_9_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram523_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram524_run box12112_9_gram524_left_eq box12112_9_gram524_right_eq box12112_9_gram525_checked box12112_9_gram528_checked

private def box12112_9_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram523_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b2637263916265326132513253869286b37676837183816365826382618286326532538286528132))).map Grid.toRows)
private def box12112_9_gram531_run0 : Option (Grid 12) := box12112_9_gram531_run0Rows.map Grid.ofRows
private theorem box12112_9_gram531_run0_eq : (box12112_9_gram523_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b2637263916265326132513253869286b37676837183816365826382618286326532538286528132)) = box12112_9_gram531_run0 := by decide +kernel

private theorem box12112_9_gram531_run : box12112_9_gram523_right.bind (run row12112Orientation.signs 24 0x21b7b1a5a194b563b2637263916265326132513253869286b37676837183816365826382618286326532538286528132) = box12112_9_gram531_run0 :=
  box12112_9_gram531_run0_eq

def box12112_9_gram531 : Tree 12 := .close 24 0x21b7b1a5a194b563b2637263916265326132513253869286b37676837183816365826382618286326532538286528132
private theorem box12112_9_gram531_checked : box12112_9_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram523_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram531_run (by decide +kernel)

def box12112_9_gram523 : Tree 12 := .split 6 0xb1609163b063936265326130 2 8 (-88640651402745) box12112_9_gram524 box12112_9_gram531
private theorem box12112_9_gram523_checked : box12112_9_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram513_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram523_run box12112_9_gram523_left_eq box12112_9_gram523_right_eq box12112_9_gram524_checked box12112_9_gram531_checked

def box12112_9_gram513 : Tree 12 := .split 2 0x92717283 3 6 (37138344233359) box12112_9_gram514 box12112_9_gram523
private theorem box12112_9_gram513_checked : box12112_9_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram512_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram513_run box12112_9_gram513_left_eq box12112_9_gram513_right_eq box12112_9_gram514_checked box12112_9_gram523_checked

private def box12112_9_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram512_right.bind (run row12112Orientation.signs 18 0x715474837183548274814381752184215186428572836183826381636382618286528132))).map Grid.toRows)
private def box12112_9_gram532_run0 : Option (Grid 12) := box12112_9_gram532_run0Rows.map Grid.ofRows
private theorem box12112_9_gram532_run0_eq : (box12112_9_gram512_right.bind (run row12112Orientation.signs 18 0x715474837183548274814381752184215186428572836183826381636382618286528132)) = box12112_9_gram532_run0 := by decide +kernel

private theorem box12112_9_gram532_run : box12112_9_gram512_right.bind (run row12112Orientation.signs 18 0x715474837183548274814381752184215186428572836183826381636382618286528132) = box12112_9_gram532_run0 :=
  box12112_9_gram532_run0_eq

def box12112_9_gram532 : Tree 12 := .close 18 0x715474837183548274814381752184215186428572836183826381636382618286528132
private theorem box12112_9_gram532_checked : box12112_9_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram512_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram532_run (by decide +kernel)

def box12112_9_gram512 : Tree 12 := .split 6 0x513251205063865265326032 2 8 (-65241769148658) box12112_9_gram513 box12112_9_gram532
private theorem box12112_9_gram512_checked : box12112_9_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram511_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram512_run box12112_9_gram512_left_eq box12112_9_gram512_right_eq box12112_9_gram513_checked box12112_9_gram532_checked

private def box12112_9_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram511_right.bind (run row12112Orientation.signs 9 0x917090629021867392717263706361326032))).map Grid.toRows)
private def box12112_9_gram533_run0 : Option (Grid 12) := box12112_9_gram533_run0Rows.map Grid.ofRows
private theorem box12112_9_gram533_run0_eq : (box12112_9_gram511_right.bind (run row12112Orientation.signs 9 0x917090629021867392717263706361326032)) = box12112_9_gram533_run0 := by decide +kernel

private theorem box12112_9_gram533_run : box12112_9_gram511_right.bind (run row12112Orientation.signs 9 0x917090629021867392717263706361326032) = box12112_9_gram533_run0 :=
  box12112_9_gram533_run0_eq

private def box12112_9_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram533_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram533_left : Option (Grid 12) := box12112_9_gram533_leftRows.map Grid.ofRows
private theorem box12112_9_gram533_left_eq : splitChild? row12112Orientation.signs box12112_9_gram533_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram533_left := by decide +kernel

private def box12112_9_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram533_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram533_right : Option (Grid 12) := box12112_9_gram533_rightRows.map Grid.ofRows
private theorem box12112_9_gram533_right_eq : splitChild? row12112Orientation.signs box12112_9_gram533_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram533_right := by decide +kernel

private def box12112_9_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram533_left.bind (run row12112Orientation.signs 12 0x421040314391936251329271916251626532927172836582))).map Grid.toRows)
private def box12112_9_gram534_run0 : Option (Grid 12) := box12112_9_gram534_run0Rows.map Grid.ofRows
private theorem box12112_9_gram534_run0_eq : (box12112_9_gram533_left.bind (run row12112Orientation.signs 12 0x421040314391936251329271916251626532927172836582)) = box12112_9_gram534_run0 := by decide +kernel

private theorem box12112_9_gram534_run : box12112_9_gram533_left.bind (run row12112Orientation.signs 12 0x421040314391936251329271916251626532927172836582) = box12112_9_gram534_run0 :=
  box12112_9_gram534_run0_eq

private def box12112_9_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram534_run0 0 0 3 6 (85280263787593) false).map Grid.toRows)
private def box12112_9_gram534_left : Option (Grid 12) := box12112_9_gram534_leftRows.map Grid.ofRows
private theorem box12112_9_gram534_left_eq : splitChild? row12112Orientation.signs box12112_9_gram534_run0 0 0 3 6 (85280263787593) false = box12112_9_gram534_left := by decide +kernel

private def box12112_9_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram534_run0 0 0 3 6 (85280263787593) true).map Grid.toRows)
private def box12112_9_gram534_right : Option (Grid 12) := box12112_9_gram534_rightRows.map Grid.ofRows
private theorem box12112_9_gram534_right_eq : splitChild? row12112Orientation.signs box12112_9_gram534_run0 0 0 3 6 (85280263787593) true = box12112_9_gram534_right := by decide +kernel

private def box12112_9_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram534_left.bind (run row12112Orientation.signs 25 0x6194643242616421432142304296409661944031432164304230421040314321439190717063936292717263916261326032))).map Grid.toRows)
private def box12112_9_gram535_run0 : Option (Grid 12) := box12112_9_gram535_run0Rows.map Grid.ofRows
private theorem box12112_9_gram535_run0_eq : (box12112_9_gram534_left.bind (run row12112Orientation.signs 25 0x6194643242616421432142304296409661944031432164304230421040314321439190717063936292717263916261326032)) = box12112_9_gram535_run0 := by decide +kernel

private theorem box12112_9_gram535_run : box12112_9_gram534_left.bind (run row12112Orientation.signs 25 0x6194643242616421432142304296409661944031432164304230421040314321439190717063936292717263916261326032) = box12112_9_gram535_run0 :=
  box12112_9_gram535_run0_eq

def box12112_9_gram535 : Tree 12 := .close 25 0x6194643242616421432142304296409661944031432164304230421040314321439190717063936292717263916261326032
private theorem box12112_9_gram535_checked : box12112_9_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram534_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram535_run (by decide +kernel)

private def box12112_9_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram534_right.bind (run row12112Orientation.signs 32 0x42b772b672b472b3b273b263b372b342b432b2614261762174216421432142304296b1a461947483b432643240314321423042968453b17240314321643042304210728540317521432172634391b120a1947683b263b0639362916261326032))).map Grid.toRows)
private def box12112_9_gram536_run0 : Option (Grid 12) := box12112_9_gram536_run0Rows.map Grid.ofRows
private theorem box12112_9_gram536_run0_eq : (box12112_9_gram534_right.bind (run row12112Orientation.signs 32 0x42b772b672b472b3b273b263b372b342b432b2614261762174216421432142304296b1a461947483b432643240314321423042968453b17240314321643042304210728540317521432172634391b120a1947683b263b0639362916261326032)) = box12112_9_gram536_run0 := by decide +kernel

private def box12112_9_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram536_run0.bind (run row12112Orientation.signs 16 0x42b772b672b472b3b273b263b372b342b432b261426176217421642143214230))).map Grid.toRows)
private def box12112_9_gram536_run32 : Option (Grid 12) := box12112_9_gram536_run32Rows.map Grid.ofRows
private theorem box12112_9_gram536_run32_eq : (box12112_9_gram536_run0.bind (run row12112Orientation.signs 16 0x42b772b672b472b3b273b263b372b342b432b261426176217421642143214230)) = box12112_9_gram536_run32 := by decide +kernel

private theorem box12112_9_gram536_run : box12112_9_gram534_right.bind (run row12112Orientation.signs 48 0x42b772b672b472b3b273b263b372b342b432b2614261762174216421432142304296b1a461947483b432643240314321423042968453b17240314321643042304210728540317521432172634391b120a1947683b263b0639362916261326032) = box12112_9_gram536_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x42b772b672b472b3b273b263b372b342b432b2614261762174216421432142304296b1a461947483b432643240314321423042968453b17240314321643042304210728540317521432172634391b120a1947683b263b0639362916261326032 box12112_9_gram536_run0_eq (box12112_9_gram536_run32_eq)

def box12112_9_gram536 : Tree 12 := .close 48 0x42b772b672b472b3b273b263b372b342b432b2614261762174216421432142304296b1a461947483b432643240314321423042968453b17240314321643042304210728540317521432172634391b120a1947683b263b0639362916261326032
private theorem box12112_9_gram536_checked : box12112_9_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram536_run (by decide +kernel)

def box12112_9_gram534 : Tree 12 := .split 12 0x421040314391936251329271916251626532927172836582 3 6 (85280263787593) box12112_9_gram535 box12112_9_gram536
private theorem box12112_9_gram534_checked : box12112_9_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram533_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram534_run box12112_9_gram534_left_eq box12112_9_gram534_right_eq box12112_9_gram535_checked box12112_9_gram536_checked

private def box12112_9_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram533_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_9_gram537_run0 : Option (Grid 12) := box12112_9_gram537_run0Rows.map Grid.ofRows
private theorem box12112_9_gram537_run0_eq : (box12112_9_gram533_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_9_gram537_run0 := by decide +kernel

private theorem box12112_9_gram537_run : box12112_9_gram533_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_9_gram537_run0 :=
  box12112_9_gram537_run0_eq

def box12112_9_gram537 : Tree 12 := .close 3 0x816286328132
private theorem box12112_9_gram537_checked : box12112_9_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram533_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram537_run (by decide +kernel)

def box12112_9_gram533 : Tree 12 := .split 9 0x917090629021867392717263706361326032 2 8 (-65241769148658) box12112_9_gram534 box12112_9_gram537
private theorem box12112_9_gram533_checked : box12112_9_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram511_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram533_run box12112_9_gram533_left_eq box12112_9_gram533_right_eq box12112_9_gram534_checked box12112_9_gram537_checked

def box12112_9_gram511 : Tree 12 := .split 14 0x32102130421032102130321021303210213061203210425372302130 3 6 (61209304010476) box12112_9_gram512 box12112_9_gram533
theorem box12112_9_gram511_checked : box12112_9_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram471_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram511_run box12112_9_gram511_left_eq box12112_9_gram511_right_eq box12112_9_gram512_checked box12112_9_gram533_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
