module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram333_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_21_gram505_run0 : Option (Grid 12) := box12112_21_gram505_run0Rows.map Grid.ofRows
private theorem box12112_21_gram505_run0_eq : (box12112_21_gram333_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210213032102130)) = box12112_21_gram505_run0 := by decide +kernel

private theorem box12112_21_gram505_run : box12112_21_gram333_right.bind (run row12112Orientation.signs 13 0x4210321021303210213032102130321021303210213032102130) = box12112_21_gram505_run0 :=
  box12112_21_gram505_run0_eq

private def box12112_21_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram505_run0 0 0 3 6 (-29406925563114) false).map Grid.toRows)
private def box12112_21_gram505_left : Option (Grid 12) := box12112_21_gram505_leftRows.map Grid.ofRows
private theorem box12112_21_gram505_left_eq : splitChild? row12112Orientation.signs box12112_21_gram505_run0 0 0 3 6 (-29406925563114) false = box12112_21_gram505_left := by decide +kernel

private def box12112_21_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram505_run0 0 0 3 6 (-29406925563114) true).map Grid.toRows)
private def box12112_21_gram505_right : Option (Grid 12) := box12112_21_gram505_rightRows.map Grid.ofRows
private theorem box12112_21_gram505_right_eq : splitChild? row12112Orientation.signs box12112_21_gram505_run0 0 0 3 6 (-29406925563114) true = box12112_21_gram505_right := by decide +kernel

private theorem box12112_21_gram506_run : box12112_21_gram505_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram505_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram505_left

private def box12112_21_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram505_left 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram506_left : Option (Grid 12) := box12112_21_gram506_leftRows.map Grid.ofRows
private theorem box12112_21_gram506_left_eq : splitChild? row12112Orientation.signs box12112_21_gram505_left 0 0 2 8 (-70675871172964) false = box12112_21_gram506_left := by decide +kernel

private def box12112_21_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram505_left 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram506_right : Option (Grid 12) := box12112_21_gram506_rightRows.map Grid.ofRows
private theorem box12112_21_gram506_right_eq : splitChild? row12112Orientation.signs box12112_21_gram505_left 0 0 2 8 (-70675871172964) true = box12112_21_gram506_right := by decide +kernel

private def box12112_21_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram506_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_21_gram507_run0 : Option (Grid 12) := box12112_21_gram507_run0Rows.map Grid.ofRows
private theorem box12112_21_gram507_run0_eq : (box12112_21_gram506_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_21_gram507_run0 := by decide +kernel

private theorem box12112_21_gram507_run : box12112_21_gram506_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_21_gram507_run0 :=
  box12112_21_gram507_run0_eq

private def box12112_21_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram507_run0 0 0 3 6 (-53112624967628) false).map Grid.toRows)
private def box12112_21_gram507_left : Option (Grid 12) := box12112_21_gram507_leftRows.map Grid.ofRows
private theorem box12112_21_gram507_left_eq : splitChild? row12112Orientation.signs box12112_21_gram507_run0 0 0 3 6 (-53112624967628) false = box12112_21_gram507_left := by decide +kernel

private def box12112_21_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram507_run0 0 0 3 6 (-53112624967628) true).map Grid.toRows)
private def box12112_21_gram507_right : Option (Grid 12) := box12112_21_gram507_rightRows.map Grid.ofRows
private theorem box12112_21_gram507_right_eq : splitChild? row12112Orientation.signs box12112_21_gram507_run0 0 0 3 6 (-53112624967628) true = box12112_21_gram507_right := by decide +kernel

private def box12112_21_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram507_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_21_gram508_run0 : Option (Grid 12) := box12112_21_gram508_run0Rows.map Grid.ofRows
private theorem box12112_21_gram508_run0_eq : (box12112_21_gram507_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_21_gram508_run0 := by decide +kernel

private theorem box12112_21_gram508_run : box12112_21_gram507_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_21_gram508_run0 :=
  box12112_21_gram508_run0_eq

def box12112_21_gram508 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_21_gram508_checked : box12112_21_gram508.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram507_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram508_run (by decide +kernel)

private def box12112_21_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram507_right.bind (run row12112Orientation.signs 3 0x867372636532))).map Grid.toRows)
private def box12112_21_gram509_run0 : Option (Grid 12) := box12112_21_gram509_run0Rows.map Grid.ofRows
private theorem box12112_21_gram509_run0_eq : (box12112_21_gram507_right.bind (run row12112Orientation.signs 3 0x867372636532)) = box12112_21_gram509_run0 := by decide +kernel

private theorem box12112_21_gram509_run : box12112_21_gram507_right.bind (run row12112Orientation.signs 3 0x867372636532) = box12112_21_gram509_run0 :=
  box12112_21_gram509_run0_eq

private def box12112_21_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram509_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram509_left : Option (Grid 12) := box12112_21_gram509_leftRows.map Grid.ofRows
private theorem box12112_21_gram509_left_eq : splitChild? row12112Orientation.signs box12112_21_gram509_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram509_left := by decide +kernel

private def box12112_21_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram509_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram509_right : Option (Grid 12) := box12112_21_gram509_rightRows.map Grid.ofRows
private theorem box12112_21_gram509_right_eq : splitChild? row12112Orientation.signs box12112_21_gram509_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram509_right := by decide +kernel

private def box12112_21_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram509_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_21_gram510_run0 : Option (Grid 12) := box12112_21_gram510_run0Rows.map Grid.ofRows
private theorem box12112_21_gram510_run0_eq : (box12112_21_gram509_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_21_gram510_run0 := by decide +kernel

private theorem box12112_21_gram510_run : box12112_21_gram509_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_21_gram510_run0 :=
  box12112_21_gram510_run0_eq

def box12112_21_gram510 : Tree 12 := .close 2 0x82968632
private theorem box12112_21_gram510_checked : box12112_21_gram510.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram509_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram510_run (by decide +kernel)

private def box12112_21_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram509_right.bind (run row12112Orientation.signs 25 0x9286928586929582956286529271659882969286728371838632813282969562927171839182813281739172713292867283))).map Grid.toRows)
private def box12112_21_gram511_run0 : Option (Grid 12) := box12112_21_gram511_run0Rows.map Grid.ofRows
private theorem box12112_21_gram511_run0_eq : (box12112_21_gram509_right.bind (run row12112Orientation.signs 25 0x9286928586929582956286529271659882969286728371838632813282969562927171839182813281739172713292867283)) = box12112_21_gram511_run0 := by decide +kernel

private theorem box12112_21_gram511_run : box12112_21_gram509_right.bind (run row12112Orientation.signs 25 0x9286928586929582956286529271659882969286728371838632813282969562927171839182813281739172713292867283) = box12112_21_gram511_run0 :=
  box12112_21_gram511_run0_eq

def box12112_21_gram511 : Tree 12 := .close 25 0x9286928586929582956286529271659882969286728371838632813282969562927171839182813281739172713292867283
private theorem box12112_21_gram511_checked : box12112_21_gram511.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram509_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram511_run (by decide +kernel)

def box12112_21_gram509 : Tree 12 := .split 3 0x867372636532 2 8 (-93538505663266) box12112_21_gram510 box12112_21_gram511
private theorem box12112_21_gram509_checked : box12112_21_gram509.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram507_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram509_run box12112_21_gram509_left_eq box12112_21_gram509_right_eq box12112_21_gram510_checked box12112_21_gram511_checked

def box12112_21_gram507 : Tree 12 := .split 3 0x927172838632 3 6 (-53112624967628) box12112_21_gram508 box12112_21_gram509
private theorem box12112_21_gram507_checked : box12112_21_gram507.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram506_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram507_run box12112_21_gram507_left_eq box12112_21_gram507_right_eq box12112_21_gram508_checked box12112_21_gram509_checked

private def box12112_21_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram506_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132))).map Grid.toRows)
private def box12112_21_gram512_run0 : Option (Grid 12) := box12112_21_gram512_run0Rows.map Grid.ofRows
private theorem box12112_21_gram512_run0_eq : (box12112_21_gram506_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132)) = box12112_21_gram512_run0 := by decide +kernel

private theorem box12112_21_gram512_run : box12112_21_gram506_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132) = box12112_21_gram512_run0 :=
  box12112_21_gram512_run0_eq

def box12112_21_gram512 : Tree 12 := .close 7 0x4321438542855482842142858132
private theorem box12112_21_gram512_checked : box12112_21_gram512.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram506_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram512_run (by decide +kernel)

def box12112_21_gram506 : Tree 12 := .split 0 0x0 2 8 (-70675871172964) box12112_21_gram507 box12112_21_gram512
private theorem box12112_21_gram506_checked : box12112_21_gram506.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram505_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram506_run box12112_21_gram506_left_eq box12112_21_gram506_right_eq box12112_21_gram507_checked box12112_21_gram512_checked

private def box12112_21_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram505_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_21_gram513_run0 : Option (Grid 12) := box12112_21_gram513_run0Rows.map Grid.ofRows
private theorem box12112_21_gram513_run0_eq : (box12112_21_gram505_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_21_gram513_run0 := by decide +kernel

private theorem box12112_21_gram513_run : box12112_21_gram505_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_21_gram513_run0 :=
  box12112_21_gram513_run0_eq

private def box12112_21_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram513_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram513_left : Option (Grid 12) := box12112_21_gram513_leftRows.map Grid.ofRows
private theorem box12112_21_gram513_left_eq : splitChild? row12112Orientation.signs box12112_21_gram513_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram513_left := by decide +kernel

private def box12112_21_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram513_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram513_right : Option (Grid 12) := box12112_21_gram513_rightRows.map Grid.ofRows
private theorem box12112_21_gram513_right_eq : splitChild? row12112Orientation.signs box12112_21_gram513_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram513_right := by decide +kernel

private def box12112_21_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram513_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram514_run0 : Option (Grid 12) := box12112_21_gram514_run0Rows.map Grid.ofRows
private theorem box12112_21_gram514_run0_eq : (box12112_21_gram513_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram514_run0 := by decide +kernel

private theorem box12112_21_gram514_run : box12112_21_gram513_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram514_run0 :=
  box12112_21_gram514_run0_eq

private def box12112_21_gram514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram514_run0 0 0 3 6 (-5701226158601) false).map Grid.toRows)
private def box12112_21_gram514_left : Option (Grid 12) := box12112_21_gram514_leftRows.map Grid.ofRows
private theorem box12112_21_gram514_left_eq : splitChild? row12112Orientation.signs box12112_21_gram514_run0 0 0 3 6 (-5701226158601) false = box12112_21_gram514_left := by decide +kernel

private def box12112_21_gram514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram514_run0 0 0 3 6 (-5701226158601) true).map Grid.toRows)
private def box12112_21_gram514_right : Option (Grid 12) := box12112_21_gram514_rightRows.map Grid.ofRows
private theorem box12112_21_gram514_right_eq : splitChild? row12112Orientation.signs box12112_21_gram514_run0 0 0 3 6 (-5701226158601) true = box12112_21_gram514_right := by decide +kernel

private def box12112_21_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram514_left.bind (run row12112Orientation.signs 5 0x93629271867372636532))).map Grid.toRows)
private def box12112_21_gram515_run0 : Option (Grid 12) := box12112_21_gram515_run0Rows.map Grid.ofRows
private theorem box12112_21_gram515_run0_eq : (box12112_21_gram514_left.bind (run row12112Orientation.signs 5 0x93629271867372636532)) = box12112_21_gram515_run0 := by decide +kernel

private theorem box12112_21_gram515_run : box12112_21_gram514_left.bind (run row12112Orientation.signs 5 0x93629271867372636532) = box12112_21_gram515_run0 :=
  box12112_21_gram515_run0_eq

private def box12112_21_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram515_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram515_left : Option (Grid 12) := box12112_21_gram515_leftRows.map Grid.ofRows
private theorem box12112_21_gram515_left_eq : splitChild? row12112Orientation.signs box12112_21_gram515_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram515_left := by decide +kernel

private def box12112_21_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram515_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram515_right : Option (Grid 12) := box12112_21_gram515_rightRows.map Grid.ofRows
private theorem box12112_21_gram515_right_eq : splitChild? row12112Orientation.signs box12112_21_gram515_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram515_right := by decide +kernel

private def box12112_21_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram515_left.bind (run row12112Orientation.signs 11 0x80328296928595829562927192867283918386328132))).map Grid.toRows)
private def box12112_21_gram516_run0 : Option (Grid 12) := box12112_21_gram516_run0Rows.map Grid.ofRows
private theorem box12112_21_gram516_run0_eq : (box12112_21_gram515_left.bind (run row12112Orientation.signs 11 0x80328296928595829562927192867283918386328132)) = box12112_21_gram516_run0 := by decide +kernel

private theorem box12112_21_gram516_run : box12112_21_gram515_left.bind (run row12112Orientation.signs 11 0x80328296928595829562927192867283918386328132) = box12112_21_gram516_run0 :=
  box12112_21_gram516_run0_eq

def box12112_21_gram516 : Tree 12 := .close 11 0x80328296928595829562927192867283918386328132
private theorem box12112_21_gram516_checked : box12112_21_gram516.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram515_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram516_run (by decide +kernel)

private def box12112_21_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram515_right.bind (run row12112Orientation.signs 8 0x81328173713270327283918381328032))).map Grid.toRows)
private def box12112_21_gram517_run0 : Option (Grid 12) := box12112_21_gram517_run0Rows.map Grid.ofRows
private theorem box12112_21_gram517_run0_eq : (box12112_21_gram515_right.bind (run row12112Orientation.signs 8 0x81328173713270327283918381328032)) = box12112_21_gram517_run0 := by decide +kernel

private theorem box12112_21_gram517_run : box12112_21_gram515_right.bind (run row12112Orientation.signs 8 0x81328173713270327283918381328032) = box12112_21_gram517_run0 :=
  box12112_21_gram517_run0_eq

private def box12112_21_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram517_run0 0 0 3 6 (-17554075860858) false).map Grid.toRows)
private def box12112_21_gram517_left : Option (Grid 12) := box12112_21_gram517_leftRows.map Grid.ofRows
private theorem box12112_21_gram517_left_eq : splitChild? row12112Orientation.signs box12112_21_gram517_run0 0 0 3 6 (-17554075860858) false = box12112_21_gram517_left := by decide +kernel

private def box12112_21_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram517_run0 0 0 3 6 (-17554075860858) true).map Grid.toRows)
private def box12112_21_gram517_right : Option (Grid 12) := box12112_21_gram517_rightRows.map Grid.ofRows
private theorem box12112_21_gram517_right_eq : splitChild? row12112Orientation.signs box12112_21_gram517_run0 0 0 3 6 (-17554075860858) true = box12112_21_gram517_right := by decide +kernel

private def box12112_21_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram517_left.bind (run row12112Orientation.signs 32 0x928690638063936290718690928690638063936292718690906380639182936292868690906393629286869090639362927190719182928686739062863276326532613260326130))).map Grid.toRows)
private def box12112_21_gram518_run0 : Option (Grid 12) := box12112_21_gram518_run0Rows.map Grid.ofRows
private theorem box12112_21_gram518_run0_eq : (box12112_21_gram517_left.bind (run row12112Orientation.signs 32 0x928690638063936290718690928690638063936292718690906380639182936292868690906393629286869090639362927190719182928686739062863276326532613260326130)) = box12112_21_gram518_run0 := by decide +kernel

private def box12112_21_gram518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram518_run0.bind (run row12112Orientation.signs 4 0x9286906380639362))).map Grid.toRows)
private def box12112_21_gram518_run32 : Option (Grid 12) := box12112_21_gram518_run32Rows.map Grid.ofRows
private theorem box12112_21_gram518_run32_eq : (box12112_21_gram518_run0.bind (run row12112Orientation.signs 4 0x9286906380639362)) = box12112_21_gram518_run32 := by decide +kernel

private theorem box12112_21_gram518_run : box12112_21_gram517_left.bind (run row12112Orientation.signs 36 0x928690638063936290718690928690638063936292718690906380639182936292868690906393629286869090639362927190719182928686739062863276326532613260326130) = box12112_21_gram518_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x928690638063936290718690928690638063936292718690906380639182936292868690906393629286869090639362927190719182928686739062863276326532613260326130 box12112_21_gram518_run0_eq (box12112_21_gram518_run32_eq)

private def box12112_21_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram518_run32 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram518_left : Option (Grid 12) := box12112_21_gram518_leftRows.map Grid.ofRows
private theorem box12112_21_gram518_left_eq : splitChild? row12112Orientation.signs box12112_21_gram518_run32 0 0 2 8 (-82107188418115) false = box12112_21_gram518_left := by decide +kernel

private def box12112_21_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram518_run32 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram518_right : Option (Grid 12) := box12112_21_gram518_rightRows.map Grid.ofRows
private theorem box12112_21_gram518_right_eq : splitChild? row12112Orientation.signs box12112_21_gram518_run32 0 0 2 8 (-82107188418115) true = box12112_21_gram518_right := by decide +kernel

private def box12112_21_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram518_left.bind (run row12112Orientation.signs 6 0x632161989182863281328690))).map Grid.toRows)
private def box12112_21_gram519_run0 : Option (Grid 12) := box12112_21_gram519_run0Rows.map Grid.ofRows
private theorem box12112_21_gram519_run0_eq : (box12112_21_gram518_left.bind (run row12112Orientation.signs 6 0x632161989182863281328690)) = box12112_21_gram519_run0 := by decide +kernel

private theorem box12112_21_gram519_run : box12112_21_gram518_left.bind (run row12112Orientation.signs 6 0x632161989182863281328690) = box12112_21_gram519_run0 :=
  box12112_21_gram519_run0_eq

def box12112_21_gram519 : Tree 12 := .close 6 0x632161989182863281328690
private theorem box12112_21_gram519_checked : box12112_21_gram519.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram518_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram519_run (by decide +kernel)

private def box12112_21_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram518_right.bind (run row12112Orientation.signs 26 0x86418431432186906480431061989086806386929082849192714251902140215496928642857183658291825182956286328132))).map Grid.toRows)
private def box12112_21_gram520_run0 : Option (Grid 12) := box12112_21_gram520_run0Rows.map Grid.ofRows
private theorem box12112_21_gram520_run0_eq : (box12112_21_gram518_right.bind (run row12112Orientation.signs 26 0x86418431432186906480431061989086806386929082849192714251902140215496928642857183658291825182956286328132)) = box12112_21_gram520_run0 := by decide +kernel

private theorem box12112_21_gram520_run : box12112_21_gram518_right.bind (run row12112Orientation.signs 26 0x86418431432186906480431061989086806386929082849192714251902140215496928642857183658291825182956286328132) = box12112_21_gram520_run0 :=
  box12112_21_gram520_run0_eq

def box12112_21_gram520 : Tree 12 := .close 26 0x86418431432186906480431061989086806386929082849192714251902140215496928642857183658291825182956286328132
private theorem box12112_21_gram520_checked : box12112_21_gram520.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram518_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram520_run (by decide +kernel)

def box12112_21_gram518 : Tree 12 := .split 36 0x928690638063936290718690928690638063936292718690906380639182936292868690906393629286869090639362927190719182928686739062863276326532613260326130 2 8 (-82107188418115) box12112_21_gram519 box12112_21_gram520
private theorem box12112_21_gram518_checked : box12112_21_gram518.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram517_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram518_run box12112_21_gram518_left_eq box12112_21_gram518_right_eq box12112_21_gram519_checked box12112_21_gram520_checked

private def box12112_21_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram517_right.bind (run row12112Orientation.signs 4 0x6130867376326032))).map Grid.toRows)
private def box12112_21_gram521_run0 : Option (Grid 12) := box12112_21_gram521_run0Rows.map Grid.ofRows
private theorem box12112_21_gram521_run0_eq : (box12112_21_gram517_right.bind (run row12112Orientation.signs 4 0x6130867376326032)) = box12112_21_gram521_run0 := by decide +kernel

private theorem box12112_21_gram521_run : box12112_21_gram517_right.bind (run row12112Orientation.signs 4 0x6130867376326032) = box12112_21_gram521_run0 :=
  box12112_21_gram521_run0_eq

private def box12112_21_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram521_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram521_left : Option (Grid 12) := box12112_21_gram521_leftRows.map Grid.ofRows
private theorem box12112_21_gram521_left_eq : splitChild? row12112Orientation.signs box12112_21_gram521_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram521_left := by decide +kernel

private def box12112_21_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram521_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram521_right : Option (Grid 12) := box12112_21_gram521_rightRows.map Grid.ofRows
private theorem box12112_21_gram521_right_eq : splitChild? row12112Orientation.signs box12112_21_gram521_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram521_right := by decide +kernel

private def box12112_21_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram521_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286728386328132))).map Grid.toRows)
private def box12112_21_gram522_run0 : Option (Grid 12) := box12112_21_gram522_run0Rows.map Grid.ofRows
private theorem box12112_21_gram522_run0_eq : (box12112_21_gram521_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286728386328132)) = box12112_21_gram522_run0 := by decide +kernel

private theorem box12112_21_gram522_run : box12112_21_gram521_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286728386328132) = box12112_21_gram522_run0 :=
  box12112_21_gram522_run0_eq

def box12112_21_gram522 : Tree 12 := .close 15 0x619464838491439186909182908290629271907190219286728386328132
private theorem box12112_21_gram522_checked : box12112_21_gram522.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram521_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram522_run (by decide +kernel)

private def box12112_21_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram521_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132))).map Grid.toRows)
private def box12112_21_gram523_run0 : Option (Grid 12) := box12112_21_gram523_run0Rows.map Grid.ofRows
private theorem box12112_21_gram523_run0_eq : (box12112_21_gram521_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132)) = box12112_21_gram523_run0 := by decide +kernel

private theorem box12112_21_gram523_run : box12112_21_gram521_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054969571752140214285728371836582518286328132) = box12112_21_gram523_run0 :=
  box12112_21_gram523_run0_eq

def box12112_21_gram523 : Tree 12 := .close 18 0x436264324281425184314321431054969571752140214285728371836582518286328132
private theorem box12112_21_gram523_checked : box12112_21_gram523.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram521_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram523_run (by decide +kernel)

def box12112_21_gram521 : Tree 12 := .split 4 0x6130867376326032 2 8 (-82107188418115) box12112_21_gram522 box12112_21_gram523
private theorem box12112_21_gram521_checked : box12112_21_gram521.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram517_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram521_run box12112_21_gram521_left_eq box12112_21_gram521_right_eq box12112_21_gram522_checked box12112_21_gram523_checked

def box12112_21_gram517 : Tree 12 := .split 8 0x81328173713270327283918381328032 3 6 (-17554075860858) box12112_21_gram518 box12112_21_gram521
private theorem box12112_21_gram517_checked : box12112_21_gram517.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram515_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram517_run box12112_21_gram517_left_eq box12112_21_gram517_right_eq box12112_21_gram518_checked box12112_21_gram521_checked

def box12112_21_gram515 : Tree 12 := .split 5 0x93629271867372636532 2 8 (-93538505663266) box12112_21_gram516 box12112_21_gram517
private theorem box12112_21_gram515_checked : box12112_21_gram515.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram514_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram515_run box12112_21_gram515_left_eq box12112_21_gram515_right_eq box12112_21_gram516_checked box12112_21_gram517_checked

private theorem box12112_21_gram524_run : box12112_21_gram514_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram514_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram514_right

private def box12112_21_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram514_right 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram524_left : Option (Grid 12) := box12112_21_gram524_leftRows.map Grid.ofRows
private theorem box12112_21_gram524_left_eq : splitChild? row12112Orientation.signs box12112_21_gram514_right 0 0 2 8 (-93538505663266) false = box12112_21_gram524_left := by decide +kernel

private def box12112_21_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram514_right 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram524_right : Option (Grid 12) := box12112_21_gram524_rightRows.map Grid.ofRows
private theorem box12112_21_gram524_right_eq : splitChild? row12112Orientation.signs box12112_21_gram514_right 0 0 2 8 (-93538505663266) true = box12112_21_gram524_right := by decide +kernel

private def box12112_21_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram524_left.bind (run row12112Orientation.signs 5 0x92719021728386328132))).map Grid.toRows)
private def box12112_21_gram525_run0 : Option (Grid 12) := box12112_21_gram525_run0Rows.map Grid.ofRows
private theorem box12112_21_gram525_run0_eq : (box12112_21_gram524_left.bind (run row12112Orientation.signs 5 0x92719021728386328132)) = box12112_21_gram525_run0 := by decide +kernel

private theorem box12112_21_gram525_run : box12112_21_gram524_left.bind (run row12112Orientation.signs 5 0x92719021728386328132) = box12112_21_gram525_run0 :=
  box12112_21_gram525_run0_eq

private def box12112_21_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram525_run0 0 0 3 6 (6151623543656) false).map Grid.toRows)
private def box12112_21_gram525_left : Option (Grid 12) := box12112_21_gram525_leftRows.map Grid.ofRows
private theorem box12112_21_gram525_left_eq : splitChild? row12112Orientation.signs box12112_21_gram525_run0 0 0 3 6 (6151623543656) false = box12112_21_gram525_left := by decide +kernel

private def box12112_21_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram525_run0 0 0 3 6 (6151623543656) true).map Grid.toRows)
private def box12112_21_gram525_right : Option (Grid 12) := box12112_21_gram525_rightRows.map Grid.ofRows
private theorem box12112_21_gram525_right_eq : splitChild? row12112Orientation.signs box12112_21_gram525_run0 0 0 3 6 (6151623543656) true = box12112_21_gram525_right := by decide +kernel

private def box12112_21_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram525_left.bind (run row12112Orientation.signs 23 0x80969063806386929362863282969286907186907063927190719031768391838673726370639362863276326032))).map Grid.toRows)
private def box12112_21_gram526_run0 : Option (Grid 12) := box12112_21_gram526_run0Rows.map Grid.ofRows
private theorem box12112_21_gram526_run0_eq : (box12112_21_gram525_left.bind (run row12112Orientation.signs 23 0x80969063806386929362863282969286907186907063927190719031768391838673726370639362863276326032)) = box12112_21_gram526_run0 := by decide +kernel

private theorem box12112_21_gram526_run : box12112_21_gram525_left.bind (run row12112Orientation.signs 23 0x80969063806386929362863282969286907186907063927190719031768391838673726370639362863276326032) = box12112_21_gram526_run0 :=
  box12112_21_gram526_run0_eq

def box12112_21_gram526 : Tree 12 := .close 23 0x80969063806386929362863282969286907186907063927190719031768391838673726370639362863276326032
private theorem box12112_21_gram526_checked : box12112_21_gram526.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram525_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram526_run (by decide +kernel)

private def box12112_21_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram525_right.bind (run row12112Orientation.signs 12 0x869090717063927176839183867390639362613260326130))).map Grid.toRows)
private def box12112_21_gram527_run0 : Option (Grid 12) := box12112_21_gram527_run0Rows.map Grid.ofRows
private theorem box12112_21_gram527_run0_eq : (box12112_21_gram525_right.bind (run row12112Orientation.signs 12 0x869090717063927176839183867390639362613260326130)) = box12112_21_gram527_run0 := by decide +kernel

private theorem box12112_21_gram527_run : box12112_21_gram525_right.bind (run row12112Orientation.signs 12 0x869090717063927176839183867390639362613260326130) = box12112_21_gram527_run0 :=
  box12112_21_gram527_run0_eq

private def box12112_21_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram527_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram527_left : Option (Grid 12) := box12112_21_gram527_leftRows.map Grid.ofRows
private theorem box12112_21_gram527_left_eq : splitChild? row12112Orientation.signs box12112_21_gram527_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram527_left := by decide +kernel

private def box12112_21_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram527_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram527_right : Option (Grid 12) := box12112_21_gram527_rightRows.map Grid.ofRows
private theorem box12112_21_gram527_right_eq : splitChild? row12112Orientation.signs box12112_21_gram527_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram527_right := by decide +kernel

private def box12112_21_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram527_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_21_gram528_run0 : Option (Grid 12) := box12112_21_gram528_run0Rows.map Grid.ofRows
private theorem box12112_21_gram528_run0_eq : (box12112_21_gram527_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_21_gram528_run0 := by decide +kernel

private theorem box12112_21_gram528_run : box12112_21_gram527_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_21_gram528_run0 :=
  box12112_21_gram528_run0_eq

def box12112_21_gram528 : Tree 12 := .close 3 0x829692868632
private theorem box12112_21_gram528_checked : box12112_21_gram528.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram527_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram528_run (by decide +kernel)

private def box12112_21_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram527_right.bind (run row12112Orientation.signs 30 0x619464838491432186909183816380634253938293629052439192718690906591837263906380639582658293825082936292868690906393629286))).map Grid.toRows)
private def box12112_21_gram529_run0 : Option (Grid 12) := box12112_21_gram529_run0Rows.map Grid.ofRows
private theorem box12112_21_gram529_run0_eq : (box12112_21_gram527_right.bind (run row12112Orientation.signs 30 0x619464838491432186909183816380634253938293629052439192718690906591837263906380639582658293825082936292868690906393629286)) = box12112_21_gram529_run0 := by decide +kernel

private theorem box12112_21_gram529_run : box12112_21_gram527_right.bind (run row12112Orientation.signs 30 0x619464838491432186909183816380634253938293629052439192718690906591837263906380639582658293825082936292868690906393629286) = box12112_21_gram529_run0 :=
  box12112_21_gram529_run0_eq

def box12112_21_gram529 : Tree 12 := .close 30 0x619464838491432186909183816380634253938293629052439192718690906591837263906380639582658293825082936292868690906393629286
private theorem box12112_21_gram529_checked : box12112_21_gram529.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram527_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram529_run (by decide +kernel)

def box12112_21_gram527 : Tree 12 := .split 12 0x869090717063927176839183867390639362613260326130 2 8 (-104969822908417) box12112_21_gram528 box12112_21_gram529
private theorem box12112_21_gram527_checked : box12112_21_gram527.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram525_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram527_run box12112_21_gram527_left_eq box12112_21_gram527_right_eq box12112_21_gram528_checked box12112_21_gram529_checked

def box12112_21_gram525 : Tree 12 := .split 5 0x92719021728386328132 3 6 (6151623543656) box12112_21_gram526 box12112_21_gram527
private theorem box12112_21_gram525_checked : box12112_21_gram525.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram524_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram525_run box12112_21_gram525_left_eq box12112_21_gram525_right_eq box12112_21_gram526_checked box12112_21_gram527_checked

private def box12112_21_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram524_right.bind (run row12112Orientation.signs 4 0x9271428581328032))).map Grid.toRows)
private def box12112_21_gram530_run0 : Option (Grid 12) := box12112_21_gram530_run0Rows.map Grid.ofRows
private theorem box12112_21_gram530_run0_eq : (box12112_21_gram524_right.bind (run row12112Orientation.signs 4 0x9271428581328032)) = box12112_21_gram530_run0 := by decide +kernel

private theorem box12112_21_gram530_run : box12112_21_gram524_right.bind (run row12112Orientation.signs 4 0x9271428581328032) = box12112_21_gram530_run0 :=
  box12112_21_gram530_run0_eq

private def box12112_21_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram530_run0 0 0 3 6 (6151623543656) false).map Grid.toRows)
private def box12112_21_gram530_left : Option (Grid 12) := box12112_21_gram530_leftRows.map Grid.ofRows
private theorem box12112_21_gram530_left_eq : splitChild? row12112Orientation.signs box12112_21_gram530_run0 0 0 3 6 (6151623543656) false = box12112_21_gram530_left := by decide +kernel

private def box12112_21_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram530_run0 0 0 3 6 (6151623543656) true).map Grid.toRows)
private def box12112_21_gram530_right : Option (Grid 12) := box12112_21_gram530_rightRows.map Grid.ofRows
private theorem box12112_21_gram530_right_eq : splitChild? row12112Orientation.signs box12112_21_gram530_run0 0 0 3 6 (6151623543656) true = box12112_21_gram530_right := by decide +kernel

private def box12112_21_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram530_left.bind (run row12112Orientation.signs 13 0x9071902191839063706393629271768386737263613260326130))).map Grid.toRows)
private def box12112_21_gram531_run0 : Option (Grid 12) := box12112_21_gram531_run0Rows.map Grid.ofRows
private theorem box12112_21_gram531_run0_eq : (box12112_21_gram530_left.bind (run row12112Orientation.signs 13 0x9071902191839063706393629271768386737263613260326130)) = box12112_21_gram531_run0 := by decide +kernel

private theorem box12112_21_gram531_run : box12112_21_gram530_left.bind (run row12112Orientation.signs 13 0x9071902191839063706393629271768386737263613260326130) = box12112_21_gram531_run0 :=
  box12112_21_gram531_run0_eq

private def box12112_21_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram531_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram531_left : Option (Grid 12) := box12112_21_gram531_leftRows.map Grid.ofRows
private theorem box12112_21_gram531_left_eq : splitChild? row12112Orientation.signs box12112_21_gram531_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram531_left := by decide +kernel

private def box12112_21_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram531_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram531_right : Option (Grid 12) := box12112_21_gram531_rightRows.map Grid.ofRows
private theorem box12112_21_gram531_right_eq : splitChild? row12112Orientation.signs box12112_21_gram531_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram531_right := by decide +kernel

private def box12112_21_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram531_left.bind (run row12112Orientation.signs 32 0x619464818690648090828491927190318690928690638063918293628690928690638063936286909286906380639362907186909286906380639382703292719071869072839063918293627281927190719286718380637063918286328132869081307683728386328032))).map Grid.toRows)
private def box12112_21_gram532_run0 : Option (Grid 12) := box12112_21_gram532_run0Rows.map Grid.ofRows
private theorem box12112_21_gram532_run0_eq : (box12112_21_gram531_left.bind (run row12112Orientation.signs 32 0x619464818690648090828491927190318690928690638063918293628690928690638063936286909286906380639362907186909286906380639382703292719071869072839063918293627281927190719286718380637063918286328132869081307683728386328032)) = box12112_21_gram532_run0 := by decide +kernel

private def box12112_21_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram532_run0.bind (run row12112Orientation.signs 22 0x6194648186906480908284919271903186909286906380639182936286909286906380639362869092869063))).map Grid.toRows)
private def box12112_21_gram532_run32 : Option (Grid 12) := box12112_21_gram532_run32Rows.map Grid.ofRows
private theorem box12112_21_gram532_run32_eq : (box12112_21_gram532_run0.bind (run row12112Orientation.signs 22 0x6194648186906480908284919271903186909286906380639182936286909286906380639362869092869063)) = box12112_21_gram532_run32 := by decide +kernel

private theorem box12112_21_gram532_run : box12112_21_gram531_left.bind (run row12112Orientation.signs 54 0x619464818690648090828491927190318690928690638063918293628690928690638063936286909286906380639362907186909286906380639382703292719071869072839063918293627281927190719286718380637063918286328132869081307683728386328032) = box12112_21_gram532_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0x619464818690648090828491927190318690928690638063918293628690928690638063936286909286906380639362907186909286906380639382703292719071869072839063918293627281927190719286718380637063918286328132869081307683728386328032 box12112_21_gram532_run0_eq (box12112_21_gram532_run32_eq)

def box12112_21_gram532 : Tree 12 := .close 54 0x619464818690648090828491927190318690928690638063918293628690928690638063936286909286906380639362907186909286906380639382703292719071869072839063918293627281927190719286718380637063918286328132869081307683728386328032
private theorem box12112_21_gram532_checked : box12112_21_gram532.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram531_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram532_run (by decide +kernel)

private def box12112_21_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram531_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132))).map Grid.toRows)
private def box12112_21_gram533_run0 : Option (Grid 12) := box12112_21_gram533_run0Rows.map Grid.ofRows
private theorem box12112_21_gram533_run0_eq : (box12112_21_gram531_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132)) = box12112_21_gram533_run0 := by decide +kernel

private theorem box12112_21_gram533_run : box12112_21_gram531_right.bind (run row12112Orientation.signs 18 0x436264324281425184314321431054966532957175214021428572837183538251828132) = box12112_21_gram533_run0 :=
  box12112_21_gram533_run0_eq

def box12112_21_gram533 : Tree 12 := .close 18 0x436264324281425184314321431054966532957175214021428572837183538251828132
private theorem box12112_21_gram533_checked : box12112_21_gram533.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram531_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram533_run (by decide +kernel)

def box12112_21_gram531 : Tree 12 := .split 13 0x9071902191839063706393629271768386737263613260326130 2 8 (-82107188418115) box12112_21_gram532 box12112_21_gram533
private theorem box12112_21_gram531_checked : box12112_21_gram531.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram530_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram531_run box12112_21_gram531_left_eq box12112_21_gram531_right_eq box12112_21_gram532_checked box12112_21_gram533_checked

private def box12112_21_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram530_right.bind (run row12112Orientation.signs 18 0x7263768386909063936292719071918372637063936290217683b1628652653260326130))).map Grid.toRows)
private def box12112_21_gram534_run0 : Option (Grid 12) := box12112_21_gram534_run0Rows.map Grid.ofRows
private theorem box12112_21_gram534_run0_eq : (box12112_21_gram530_right.bind (run row12112Orientation.signs 18 0x7263768386909063936292719071918372637063936290217683b1628652653260326130)) = box12112_21_gram534_run0 := by decide +kernel

private theorem box12112_21_gram534_run : box12112_21_gram530_right.bind (run row12112Orientation.signs 18 0x7263768386909063936292719071918372637063936290217683b1628652653260326130) = box12112_21_gram534_run0 :=
  box12112_21_gram534_run0_eq

private def box12112_21_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram534_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram534_left : Option (Grid 12) := box12112_21_gram534_leftRows.map Grid.ofRows
private theorem box12112_21_gram534_left_eq : splitChild? row12112Orientation.signs box12112_21_gram534_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram534_left := by decide +kernel

private def box12112_21_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram534_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram534_right : Option (Grid 12) := box12112_21_gram534_rightRows.map Grid.ofRows
private theorem box12112_21_gram534_right_eq : splitChild? row12112Orientation.signs box12112_21_gram534_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram534_right := by decide +kernel

private def box12112_21_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram534_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b2635382b3725321b276768372835182863281328690728081308032))).map Grid.toRows)
private def box12112_21_gram535_run0 : Option (Grid 12) := box12112_21_gram535_run0Rows.map Grid.ofRows
private theorem box12112_21_gram535_run0_eq : (box12112_21_gram534_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b2635382b3725321b276768372835182863281328690728081308032)) = box12112_21_gram535_run0 := by decide +kernel

private theorem box12112_21_gram535_run : box12112_21_gram534_left.bind (run row12112Orientation.signs 24 0xb263b372b263b372b263b372b263b372b263b372b2635382b3725321b276768372835182863281328690728081308032) = box12112_21_gram535_run0 :=
  box12112_21_gram535_run0_eq

private def box12112_21_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram535_run0 0 0 2 3 (95748684525073) false).map Grid.toRows)
private def box12112_21_gram535_left : Option (Grid 12) := box12112_21_gram535_leftRows.map Grid.ofRows
private theorem box12112_21_gram535_left_eq : splitChild? row12112Orientation.signs box12112_21_gram535_run0 0 0 2 3 (95748684525073) false = box12112_21_gram535_left := by decide +kernel

private def box12112_21_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram535_run0 0 0 2 3 (95748684525073) true).map Grid.toRows)
private def box12112_21_gram535_right : Option (Grid 12) := box12112_21_gram535_rightRows.map Grid.ofRows
private theorem box12112_21_gram535_right_eq : splitChild? row12112Orientation.signs box12112_21_gram535_run0 0 0 2 3 (95748684525073) true = box12112_21_gram535_right := by decide +kernel

private def box12112_21_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram535_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130))).map Grid.toRows)
private def box12112_21_gram536_run0 : Option (Grid 12) := box12112_21_gram536_run0Rows.map Grid.ofRows
private theorem box12112_21_gram536_run0_eq : (box12112_21_gram535_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130)) = box12112_21_gram536_run0 := by decide +kernel

private theorem box12112_21_gram536_run : box12112_21_gram535_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130) = box12112_21_gram536_run0 :=
  box12112_21_gram536_run0_eq

def box12112_21_gram536 : Tree 12 := .close 16 0x21b7b1a5a19472837183b563b263658253829182518286326532813251322130
private theorem box12112_21_gram536_checked : box12112_21_gram536.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram535_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram536_run (by decide +kernel)

private def box12112_21_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram535_right.bind (run row12112Orientation.signs 32 0x905454b3b563b4635463b45364535382b3729562653292714321213043104210321054969286728391837183b563b26342535382b3729562863265328132927140212130))).map Grid.toRows)
private def box12112_21_gram537_run0 : Option (Grid 12) := box12112_21_gram537_run0Rows.map Grid.ofRows
private theorem box12112_21_gram537_run0_eq : (box12112_21_gram535_right.bind (run row12112Orientation.signs 32 0x905454b3b563b4635463b45364535382b3729562653292714321213043104210321054969286728391837183b563b26342535382b3729562863265328132927140212130)) = box12112_21_gram537_run0 := by decide +kernel

private def box12112_21_gram537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram537_run0.bind (run row12112Orientation.signs 2 0x905454b3))).map Grid.toRows)
private def box12112_21_gram537_run32 : Option (Grid 12) := box12112_21_gram537_run32Rows.map Grid.ofRows
private theorem box12112_21_gram537_run32_eq : (box12112_21_gram537_run0.bind (run row12112Orientation.signs 2 0x905454b3)) = box12112_21_gram537_run32 := by decide +kernel

private theorem box12112_21_gram537_run : box12112_21_gram535_right.bind (run row12112Orientation.signs 34 0x905454b3b563b4635463b45364535382b3729562653292714321213043104210321054969286728391837183b563b26342535382b3729562863265328132927140212130) = box12112_21_gram537_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x905454b3b563b4635463b45364535382b3729562653292714321213043104210321054969286728391837183b563b26342535382b3729562863265328132927140212130 box12112_21_gram537_run0_eq (box12112_21_gram537_run32_eq)

def box12112_21_gram537 : Tree 12 := .close 34 0x905454b3b563b4635463b45364535382b3729562653292714321213043104210321054969286728391837183b563b26342535382b3729562863265328132927140212130
private theorem box12112_21_gram537_checked : box12112_21_gram537.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram535_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram537_run (by decide +kernel)

def box12112_21_gram535 : Tree 12 := .split 24 0xb263b372b263b372b263b372b263b372b263b372b2635382b3725321b276768372835182863281328690728081308032 2 3 (95748684525073) box12112_21_gram536 box12112_21_gram537
private theorem box12112_21_gram535_checked : box12112_21_gram535.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram534_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram535_run box12112_21_gram535_left_eq box12112_21_gram535_right_eq box12112_21_gram536_checked box12112_21_gram537_checked

private def box12112_21_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram534_right.bind (run row12112Orientation.signs 18 0x634264324281425184314321431054969571752140214285728371836582518286328132))).map Grid.toRows)
private def box12112_21_gram538_run0 : Option (Grid 12) := box12112_21_gram538_run0Rows.map Grid.ofRows
private theorem box12112_21_gram538_run0_eq : (box12112_21_gram534_right.bind (run row12112Orientation.signs 18 0x634264324281425184314321431054969571752140214285728371836582518286328132)) = box12112_21_gram538_run0 := by decide +kernel

private theorem box12112_21_gram538_run : box12112_21_gram534_right.bind (run row12112Orientation.signs 18 0x634264324281425184314321431054969571752140214285728371836582518286328132) = box12112_21_gram538_run0 :=
  box12112_21_gram538_run0_eq

def box12112_21_gram538 : Tree 12 := .close 18 0x634264324281425184314321431054969571752140214285728371836582518286328132
private theorem box12112_21_gram538_checked : box12112_21_gram538.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram534_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram538_run (by decide +kernel)

def box12112_21_gram534 : Tree 12 := .split 18 0x7263768386909063936292719071918372637063936290217683b1628652653260326130 2 8 (-82107188418115) box12112_21_gram535 box12112_21_gram538
private theorem box12112_21_gram534_checked : box12112_21_gram534.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram530_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram534_run box12112_21_gram534_left_eq box12112_21_gram534_right_eq box12112_21_gram535_checked box12112_21_gram538_checked

def box12112_21_gram530 : Tree 12 := .split 4 0x9271428581328032 3 6 (6151623543656) box12112_21_gram531 box12112_21_gram534
private theorem box12112_21_gram530_checked : box12112_21_gram530.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram524_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram530_run box12112_21_gram530_left_eq box12112_21_gram530_right_eq box12112_21_gram531_checked box12112_21_gram534_checked

def box12112_21_gram524 : Tree 12 := .split 0 0x0 2 8 (-93538505663266) box12112_21_gram525 box12112_21_gram530
private theorem box12112_21_gram524_checked : box12112_21_gram524.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram514_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram524_run box12112_21_gram524_left_eq box12112_21_gram524_right_eq box12112_21_gram525_checked box12112_21_gram530_checked

def box12112_21_gram514 : Tree 12 := .split 1 0x7283 3 6 (-5701226158601) box12112_21_gram515 box12112_21_gram524
private theorem box12112_21_gram514_checked : box12112_21_gram514.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram513_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram514_run box12112_21_gram514_left_eq box12112_21_gram514_right_eq box12112_21_gram515_checked box12112_21_gram524_checked

private def box12112_21_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram513_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132))).map Grid.toRows)
private def box12112_21_gram539_run0 : Option (Grid 12) := box12112_21_gram539_run0Rows.map Grid.ofRows
private theorem box12112_21_gram539_run0_eq : (box12112_21_gram513_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132)) = box12112_21_gram539_run0 := by decide +kernel

private theorem box12112_21_gram539_run : box12112_21_gram513_right.bind (run row12112Orientation.signs 7 0x4321438542855482842142858132) = box12112_21_gram539_run0 :=
  box12112_21_gram539_run0_eq

def box12112_21_gram539 : Tree 12 := .close 7 0x4321438542855482842142858132
private theorem box12112_21_gram539_checked : box12112_21_gram539.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram513_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram539_run (by decide +kernel)

def box12112_21_gram513 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-70675871172964) box12112_21_gram514 box12112_21_gram539
private theorem box12112_21_gram513_checked : box12112_21_gram513.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram505_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram513_run box12112_21_gram513_left_eq box12112_21_gram513_right_eq box12112_21_gram514_checked box12112_21_gram539_checked

def box12112_21_gram505 : Tree 12 := .split 13 0x4210321021303210213032102130321021303210213032102130 3 6 (-29406925563114) box12112_21_gram506 box12112_21_gram513
theorem box12112_21_gram505_checked : box12112_21_gram505.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram505_run box12112_21_gram505_left_eq box12112_21_gram505_right_eq box12112_21_gram506_checked box12112_21_gram513_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
