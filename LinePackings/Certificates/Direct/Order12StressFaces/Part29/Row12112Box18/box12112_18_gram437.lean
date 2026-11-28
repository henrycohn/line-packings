module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box18.Bounds

/-! # Gram checks for row 12112 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_18_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram291_right.bind (run row12112Orientation.signs 14 0x21304210321021303210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_18_gram437_run0 : Option (Grid 12) := box12112_18_gram437_run0Rows.map Grid.ofRows
private theorem box12112_18_gram437_run0_eq : (box12112_18_gram291_right.bind (run row12112Orientation.signs 14 0x21304210321021303210213032102130321021303210213032102130)) = box12112_18_gram437_run0 := by decide +kernel

private theorem box12112_18_gram437_run : box12112_18_gram291_right.bind (run row12112Orientation.signs 14 0x21304210321021303210213032102130321021303210213032102130) = box12112_18_gram437_run0 :=
  box12112_18_gram437_run0_eq

private def box12112_18_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram437_run0 0 0 3 6 (-30829515648429) false).map Grid.toRows)
private def box12112_18_gram437_left : Option (Grid 12) := box12112_18_gram437_leftRows.map Grid.ofRows
private theorem box12112_18_gram437_left_eq : splitChild? row12112Orientation.signs box12112_18_gram437_run0 0 0 3 6 (-30829515648429) false = box12112_18_gram437_left := by decide +kernel

private def box12112_18_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram437_run0 0 0 3 6 (-30829515648429) true).map Grid.toRows)
private def box12112_18_gram437_right : Option (Grid 12) := box12112_18_gram437_rightRows.map Grid.ofRows
private theorem box12112_18_gram437_right_eq : splitChild? row12112Orientation.signs box12112_18_gram437_run0 0 0 3 6 (-30829515648429) true = box12112_18_gram437_right := by decide +kernel

private theorem box12112_18_gram438_run : box12112_18_gram437_left.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram437_left :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram437_left

private def box12112_18_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram437_left 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram438_left : Option (Grid 12) := box12112_18_gram438_leftRows.map Grid.ofRows
private theorem box12112_18_gram438_left_eq : splitChild? row12112Orientation.signs box12112_18_gram437_left 0 0 2 8 (-69312436210029) false = box12112_18_gram438_left := by decide +kernel

private def box12112_18_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram437_left 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram438_right : Option (Grid 12) := box12112_18_gram438_rightRows.map Grid.ofRows
private theorem box12112_18_gram438_right_eq : splitChild? row12112Orientation.signs box12112_18_gram437_left 0 0 2 8 (-69312436210029) true = box12112_18_gram438_right := by decide +kernel

private def box12112_18_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram438_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_18_gram439_run0 : Option (Grid 12) := box12112_18_gram439_run0Rows.map Grid.ofRows
private theorem box12112_18_gram439_run0_eq : (box12112_18_gram438_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_18_gram439_run0 := by decide +kernel

private theorem box12112_18_gram439_run : box12112_18_gram438_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_18_gram439_run0 :=
  box12112_18_gram439_run0_eq

private def box12112_18_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram439_run0 0 0 3 6 (-54622166489394) false).map Grid.toRows)
private def box12112_18_gram439_left : Option (Grid 12) := box12112_18_gram439_leftRows.map Grid.ofRows
private theorem box12112_18_gram439_left_eq : splitChild? row12112Orientation.signs box12112_18_gram439_run0 0 0 3 6 (-54622166489394) false = box12112_18_gram439_left := by decide +kernel

private def box12112_18_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram439_run0 0 0 3 6 (-54622166489394) true).map Grid.toRows)
private def box12112_18_gram439_right : Option (Grid 12) := box12112_18_gram439_rightRows.map Grid.ofRows
private theorem box12112_18_gram439_right_eq : splitChild? row12112Orientation.signs box12112_18_gram439_run0 0 0 3 6 (-54622166489394) true = box12112_18_gram439_right := by decide +kernel

private def box12112_18_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram439_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532))).map Grid.toRows)
private def box12112_18_gram440_run0 : Option (Grid 12) := box12112_18_gram440_run0Rows.map Grid.ofRows
private theorem box12112_18_gram440_run0_eq : (box12112_18_gram439_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532)) = box12112_18_gram440_run0 := by decide +kernel

private theorem box12112_18_gram440_run : box12112_18_gram439_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532) = box12112_18_gram440_run0 :=
  box12112_18_gram440_run0_eq

def box12112_18_gram440 : Tree 12 := .close 6 0x829692869285956286326532
private theorem box12112_18_gram440_checked : box12112_18_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram440_run (by decide +kernel)

private def box12112_18_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram439_right.bind (run row12112Orientation.signs 6 0x956291838673726393626532))).map Grid.toRows)
private def box12112_18_gram441_run0 : Option (Grid 12) := box12112_18_gram441_run0Rows.map Grid.ofRows
private theorem box12112_18_gram441_run0_eq : (box12112_18_gram439_right.bind (run row12112Orientation.signs 6 0x956291838673726393626532)) = box12112_18_gram441_run0 := by decide +kernel

private theorem box12112_18_gram441_run : box12112_18_gram439_right.bind (run row12112Orientation.signs 6 0x956291838673726393626532) = box12112_18_gram441_run0 :=
  box12112_18_gram441_run0_eq

private def box12112_18_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram441_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram441_left : Option (Grid 12) := box12112_18_gram441_leftRows.map Grid.ofRows
private theorem box12112_18_gram441_left_eq : splitChild? row12112Orientation.signs box12112_18_gram441_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram441_left := by decide +kernel

private def box12112_18_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram441_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram441_right : Option (Grid 12) := box12112_18_gram441_rightRows.map Grid.ofRows
private theorem box12112_18_gram441_right_eq : splitChild? row12112Orientation.signs box12112_18_gram441_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram441_right := by decide +kernel

private def box12112_18_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram441_left.bind (run row12112Orientation.signs 3 0x829692858632))).map Grid.toRows)
private def box12112_18_gram442_run0 : Option (Grid 12) := box12112_18_gram442_run0Rows.map Grid.ofRows
private theorem box12112_18_gram442_run0_eq : (box12112_18_gram441_left.bind (run row12112Orientation.signs 3 0x829692858632)) = box12112_18_gram442_run0 := by decide +kernel

private theorem box12112_18_gram442_run : box12112_18_gram441_left.bind (run row12112Orientation.signs 3 0x829692858632) = box12112_18_gram442_run0 :=
  box12112_18_gram442_run0_eq

def box12112_18_gram442 : Tree 12 := .close 3 0x829692858632
private theorem box12112_18_gram442_checked : box12112_18_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram441_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram442_run (by decide +kernel)

private def box12112_18_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram441_right.bind (run row12112Orientation.signs 25 0x9286928586929562865292716598829692867283718386328132829686329271829691829562927192867283718391828132))).map Grid.toRows)
private def box12112_18_gram443_run0 : Option (Grid 12) := box12112_18_gram443_run0Rows.map Grid.ofRows
private theorem box12112_18_gram443_run0_eq : (box12112_18_gram441_right.bind (run row12112Orientation.signs 25 0x9286928586929562865292716598829692867283718386328132829686329271829691829562927192867283718391828132)) = box12112_18_gram443_run0 := by decide +kernel

private theorem box12112_18_gram443_run : box12112_18_gram441_right.bind (run row12112Orientation.signs 25 0x9286928586929562865292716598829692867283718386328132829686329271829691829562927192867283718391828132) = box12112_18_gram443_run0 :=
  box12112_18_gram443_run0_eq

def box12112_18_gram443 : Tree 12 := .close 25 0x9286928586929562865292716598829692867283718386328132829686329271829691829562927192867283718391828132
private theorem box12112_18_gram443_checked : box12112_18_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram443_run (by decide +kernel)

def box12112_18_gram441 : Tree 12 := .split 6 0x956291838673726393626532 2 8 (-92309950884087) box12112_18_gram442 box12112_18_gram443
private theorem box12112_18_gram441_checked : box12112_18_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram439_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram441_run box12112_18_gram441_left_eq box12112_18_gram441_right_eq box12112_18_gram442_checked box12112_18_gram443_checked

def box12112_18_gram439 : Tree 12 := .split 4 0x9271728386328132 3 6 (-54622166489394) box12112_18_gram440 box12112_18_gram441
private theorem box12112_18_gram439_checked : box12112_18_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram439_run box12112_18_gram439_left_eq box12112_18_gram439_right_eq box12112_18_gram440_checked box12112_18_gram441_checked

private def box12112_18_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram438_right.bind (run row12112Orientation.signs 10 0x4321423043204385428554828421402142858132))).map Grid.toRows)
private def box12112_18_gram444_run0 : Option (Grid 12) := box12112_18_gram444_run0Rows.map Grid.ofRows
private theorem box12112_18_gram444_run0_eq : (box12112_18_gram438_right.bind (run row12112Orientation.signs 10 0x4321423043204385428554828421402142858132)) = box12112_18_gram444_run0 := by decide +kernel

private theorem box12112_18_gram444_run : box12112_18_gram438_right.bind (run row12112Orientation.signs 10 0x4321423043204385428554828421402142858132) = box12112_18_gram444_run0 :=
  box12112_18_gram444_run0_eq

def box12112_18_gram444 : Tree 12 := .close 10 0x4321423043204385428554828421402142858132
private theorem box12112_18_gram444_checked : box12112_18_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram438_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram444_run (by decide +kernel)

def box12112_18_gram438 : Tree 12 := .split 0 0x0 2 8 (-69312436210029) box12112_18_gram439 box12112_18_gram444
private theorem box12112_18_gram438_checked : box12112_18_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram437_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram438_run box12112_18_gram438_left_eq box12112_18_gram438_right_eq box12112_18_gram439_checked box12112_18_gram444_checked

private def box12112_18_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram437_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_18_gram445_run0 : Option (Grid 12) := box12112_18_gram445_run0Rows.map Grid.ofRows
private theorem box12112_18_gram445_run0_eq : (box12112_18_gram437_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_18_gram445_run0 := by decide +kernel

private theorem box12112_18_gram445_run : box12112_18_gram437_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_18_gram445_run0 :=
  box12112_18_gram445_run0_eq

private def box12112_18_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram445_run0 0 0 2 8 (-69312436210029) false).map Grid.toRows)
private def box12112_18_gram445_left : Option (Grid 12) := box12112_18_gram445_leftRows.map Grid.ofRows
private theorem box12112_18_gram445_left_eq : splitChild? row12112Orientation.signs box12112_18_gram445_run0 0 0 2 8 (-69312436210029) false = box12112_18_gram445_left := by decide +kernel

private def box12112_18_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram445_run0 0 0 2 8 (-69312436210029) true).map Grid.toRows)
private def box12112_18_gram445_right : Option (Grid 12) := box12112_18_gram445_rightRows.map Grid.ofRows
private theorem box12112_18_gram445_right_eq : splitChild? row12112Orientation.signs box12112_18_gram445_run0 0 0 2 8 (-69312436210029) true = box12112_18_gram445_right := by decide +kernel

private def box12112_18_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram445_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_18_gram446_run0 : Option (Grid 12) := box12112_18_gram446_run0Rows.map Grid.ofRows
private theorem box12112_18_gram446_run0_eq : (box12112_18_gram445_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_18_gram446_run0 := by decide +kernel

private theorem box12112_18_gram446_run : box12112_18_gram445_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_18_gram446_run0 :=
  box12112_18_gram446_run0_eq

private def box12112_18_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram446_run0 0 0 3 6 (-7036864807464) false).map Grid.toRows)
private def box12112_18_gram446_left : Option (Grid 12) := box12112_18_gram446_leftRows.map Grid.ofRows
private theorem box12112_18_gram446_left_eq : splitChild? row12112Orientation.signs box12112_18_gram446_run0 0 0 3 6 (-7036864807464) false = box12112_18_gram446_left := by decide +kernel

private def box12112_18_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram446_run0 0 0 3 6 (-7036864807464) true).map Grid.toRows)
private def box12112_18_gram446_right : Option (Grid 12) := box12112_18_gram446_rightRows.map Grid.ofRows
private theorem box12112_18_gram446_right_eq : splitChild? row12112Orientation.signs box12112_18_gram446_run0 0 0 3 6 (-7036864807464) true = box12112_18_gram446_right := by decide +kernel

private def box12112_18_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram446_left.bind (run row12112Orientation.signs 5 0x91839362927172636532))).map Grid.toRows)
private def box12112_18_gram447_run0 : Option (Grid 12) := box12112_18_gram447_run0Rows.map Grid.ofRows
private theorem box12112_18_gram447_run0_eq : (box12112_18_gram446_left.bind (run row12112Orientation.signs 5 0x91839362927172636532)) = box12112_18_gram447_run0 := by decide +kernel

private theorem box12112_18_gram447_run : box12112_18_gram446_left.bind (run row12112Orientation.signs 5 0x91839362927172636532) = box12112_18_gram447_run0 :=
  box12112_18_gram447_run0_eq

private def box12112_18_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram447_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram447_left : Option (Grid 12) := box12112_18_gram447_leftRows.map Grid.ofRows
private theorem box12112_18_gram447_left_eq : splitChild? row12112Orientation.signs box12112_18_gram447_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram447_left := by decide +kernel

private def box12112_18_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram447_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram447_right : Option (Grid 12) := box12112_18_gram447_rightRows.map Grid.ofRows
private theorem box12112_18_gram447_right_eq : splitChild? row12112Orientation.signs box12112_18_gram447_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram447_right := by decide +kernel

private def box12112_18_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram447_left.bind (run row12112Orientation.signs 14 0x92868695928595639582938295628632829692717283918386328132))).map Grid.toRows)
private def box12112_18_gram448_run0 : Option (Grid 12) := box12112_18_gram448_run0Rows.map Grid.ofRows
private theorem box12112_18_gram448_run0_eq : (box12112_18_gram447_left.bind (run row12112Orientation.signs 14 0x92868695928595639582938295628632829692717283918386328132)) = box12112_18_gram448_run0 := by decide +kernel

private theorem box12112_18_gram448_run : box12112_18_gram447_left.bind (run row12112Orientation.signs 14 0x92868695928595639582938295628632829692717283918386328132) = box12112_18_gram448_run0 :=
  box12112_18_gram448_run0_eq

def box12112_18_gram448 : Tree 12 := .close 14 0x92868695928595639582938295628632829692717283918386328132
private theorem box12112_18_gram448_checked : box12112_18_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram447_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram448_run (by decide +kernel)

private def box12112_18_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram447_right.bind (run row12112Orientation.signs 4 0x7032728371838132))).map Grid.toRows)
private def box12112_18_gram449_run0 : Option (Grid 12) := box12112_18_gram449_run0Rows.map Grid.ofRows
private theorem box12112_18_gram449_run0_eq : (box12112_18_gram447_right.bind (run row12112Orientation.signs 4 0x7032728371838132)) = box12112_18_gram449_run0 := by decide +kernel

private theorem box12112_18_gram449_run : box12112_18_gram447_right.bind (run row12112Orientation.signs 4 0x7032728371838132) = box12112_18_gram449_run0 :=
  box12112_18_gram449_run0_eq

private def box12112_18_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram449_run0 0 0 3 6 (-18933190227947) false).map Grid.toRows)
private def box12112_18_gram449_left : Option (Grid 12) := box12112_18_gram449_leftRows.map Grid.ofRows
private theorem box12112_18_gram449_left_eq : splitChild? row12112Orientation.signs box12112_18_gram449_run0 0 0 3 6 (-18933190227947) false = box12112_18_gram449_left := by decide +kernel

private def box12112_18_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram449_run0 0 0 3 6 (-18933190227947) true).map Grid.toRows)
private def box12112_18_gram449_right : Option (Grid 12) := box12112_18_gram449_rightRows.map Grid.ofRows
private theorem box12112_18_gram449_right_eq : splitChild? row12112Orientation.signs box12112_18_gram449_run0 0 0 3 6 (-18933190227947) true = box12112_18_gram449_right := by decide +kernel

private def box12112_18_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram449_left.bind (run row12112Orientation.signs 32 0x80648491649164814081403186906480918061989086816380638491439190718690806391829082906286909286806390718690806391829062869092869063806393628690928690638063936292719071869092869063806391829362869092868063869090639362927190719286806391829062863261309286867386327632613260326130))).map Grid.toRows)
private def box12112_18_gram450_run0 : Option (Grid 12) := box12112_18_gram450_run0Rows.map Grid.ofRows
private theorem box12112_18_gram450_run0_eq : (box12112_18_gram449_left.bind (run row12112Orientation.signs 32 0x80648491649164814081403186906480918061989086816380638491439190718690806391829082906286909286806390718690806391829062869092869063806393628690928690638063936292719071869092869063806391829362869092868063869090639362927190719286806391829062863261309286867386327632613260326130)) = box12112_18_gram450_run0 := by decide +kernel

private def box12112_18_gram450_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram450_run0.bind (run row12112Orientation.signs 32 0x806484916491648140814031869064809180619890868163806384914391907186908063918290829062869092868063907186908063918290628690928690638063936286909286))).map Grid.toRows)
private def box12112_18_gram450_run32 : Option (Grid 12) := box12112_18_gram450_run32Rows.map Grid.ofRows
private theorem box12112_18_gram450_run32_eq : (box12112_18_gram450_run0.bind (run row12112Orientation.signs 32 0x806484916491648140814031869064809180619890868163806384914391907186908063918290829062869092868063907186908063918290628690928690638063936286909286)) = box12112_18_gram450_run32 := by decide +kernel

private def box12112_18_gram450_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram450_run32.bind (run row12112Orientation.signs 4 0x8064849164916481))).map Grid.toRows)
private def box12112_18_gram450_run64 : Option (Grid 12) := box12112_18_gram450_run64Rows.map Grid.ofRows
private theorem box12112_18_gram450_run64_eq : (box12112_18_gram450_run32.bind (run row12112Orientation.signs 4 0x8064849164916481)) = box12112_18_gram450_run64 := by decide +kernel

private theorem box12112_18_gram450_run : box12112_18_gram449_left.bind (run row12112Orientation.signs 68 0x80648491649164814081403186906480918061989086816380638491439190718690806391829082906286909286806390718690806391829062869092869063806393628690928690638063936292719071869092869063806391829362869092868063869090639362927190719286806391829062863261309286867386327632613260326130) = box12112_18_gram450_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x80648491649164814081403186906480918061989086816380638491439190718690806391829082906286909286806390718690806391829062869092869063806393628690928690638063936292719071869092869063806391829362869092868063869090639362927190719286806391829062863261309286867386327632613260326130 box12112_18_gram450_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x806484916491648140814031869064809180619890868163806384914391907186908063918290829062869092868063907186908063918290628690928690638063936286909286 box12112_18_gram450_run32_eq (box12112_18_gram450_run64_eq))

def box12112_18_gram450 : Tree 12 := .close 68 0x80648491649164814081403186906480918061989086816380638491439190718690806391829082906286909286806390718690806391829062869092869063806393628690928690638063936292719071869092869063806391829362869092868063869090639362927190719286806391829062863261309286867386327632613260326130
private theorem box12112_18_gram450_checked : box12112_18_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram450_run (by decide +kernel)

private def box12112_18_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram449_right.bind (run row12112Orientation.signs 3 0x613086737632))).map Grid.toRows)
private def box12112_18_gram451_run0 : Option (Grid 12) := box12112_18_gram451_run0Rows.map Grid.ofRows
private theorem box12112_18_gram451_run0_eq : (box12112_18_gram449_right.bind (run row12112Orientation.signs 3 0x613086737632)) = box12112_18_gram451_run0 := by decide +kernel

private theorem box12112_18_gram451_run : box12112_18_gram449_right.bind (run row12112Orientation.signs 3 0x613086737632) = box12112_18_gram451_run0 :=
  box12112_18_gram451_run0_eq

private def box12112_18_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram451_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram451_left : Option (Grid 12) := box12112_18_gram451_leftRows.map Grid.ofRows
private theorem box12112_18_gram451_left_eq : splitChild? row12112Orientation.signs box12112_18_gram451_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram451_left := by decide +kernel

private def box12112_18_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram451_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram451_right : Option (Grid 12) := box12112_18_gram451_rightRows.map Grid.ofRows
private theorem box12112_18_gram451_right_eq : splitChild? row12112Orientation.signs box12112_18_gram451_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram451_right := by decide +kernel

private def box12112_18_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram451_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032))).map Grid.toRows)
private def box12112_18_gram452_run0 : Option (Grid 12) := box12112_18_gram452_run0Rows.map Grid.ofRows
private theorem box12112_18_gram452_run0_eq : (box12112_18_gram451_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032)) = box12112_18_gram452_run0 := by decide +kernel

private theorem box12112_18_gram452_run : box12112_18_gram451_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032) = box12112_18_gram452_run0 :=
  box12112_18_gram452_run0_eq

def box12112_18_gram452 : Tree 12 := .close 15 0x619464838491439186909182908290629271907190219286863281328032
private theorem box12112_18_gram452_checked : box12112_18_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram451_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram452_run (by decide +kernel)

private def box12112_18_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram451_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132))).map Grid.toRows)
private def box12112_18_gram453_run0 : Option (Grid 12) := box12112_18_gram453_run0Rows.map Grid.ofRows
private theorem box12112_18_gram453_run0_eq : (box12112_18_gram451_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132)) = box12112_18_gram453_run0 := by decide +kernel

private theorem box12112_18_gram453_run : box12112_18_gram451_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132) = box12112_18_gram453_run0 :=
  box12112_18_gram453_run0_eq

def box12112_18_gram453 : Tree 12 := .close 9 0x436264324281843143214310402142858132
private theorem box12112_18_gram453_checked : box12112_18_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram451_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram453_run (by decide +kernel)

def box12112_18_gram451 : Tree 12 := .split 3 0x613086737632 2 8 (-80811193547058) box12112_18_gram452 box12112_18_gram453
private theorem box12112_18_gram451_checked : box12112_18_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram449_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram451_run box12112_18_gram451_left_eq box12112_18_gram451_right_eq box12112_18_gram452_checked box12112_18_gram453_checked

def box12112_18_gram449 : Tree 12 := .split 4 0x7032728371838132 3 6 (-18933190227947) box12112_18_gram450 box12112_18_gram451
private theorem box12112_18_gram449_checked : box12112_18_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram447_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram449_run box12112_18_gram449_left_eq box12112_18_gram449_right_eq box12112_18_gram450_checked box12112_18_gram451_checked

def box12112_18_gram447 : Tree 12 := .split 5 0x91839362927172636532 2 8 (-92309950884087) box12112_18_gram448 box12112_18_gram449
private theorem box12112_18_gram447_checked : box12112_18_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram446_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram447_run box12112_18_gram447_left_eq box12112_18_gram447_right_eq box12112_18_gram448_checked box12112_18_gram449_checked

private theorem box12112_18_gram454_run : box12112_18_gram446_right.bind (run row12112Orientation.signs 0 0x0) = box12112_18_gram446_right :=
  run_from_zero row12112Orientation.signs 0 box12112_18_gram446_right

private def box12112_18_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram446_right 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram454_left : Option (Grid 12) := box12112_18_gram454_leftRows.map Grid.ofRows
private theorem box12112_18_gram454_left_eq : splitChild? row12112Orientation.signs box12112_18_gram446_right 0 0 2 8 (-92309950884087) false = box12112_18_gram454_left := by decide +kernel

private def box12112_18_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram446_right 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram454_right : Option (Grid 12) := box12112_18_gram454_rightRows.map Grid.ofRows
private theorem box12112_18_gram454_right_eq : splitChild? row12112Orientation.signs box12112_18_gram446_right 0 0 2 8 (-92309950884087) true = box12112_18_gram454_right := by decide +kernel

private def box12112_18_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram454_left.bind (run row12112Orientation.signs 7 0x9021728592717521728386328132))).map Grid.toRows)
private def box12112_18_gram455_run0 : Option (Grid 12) := box12112_18_gram455_run0Rows.map Grid.ofRows
private theorem box12112_18_gram455_run0_eq : (box12112_18_gram454_left.bind (run row12112Orientation.signs 7 0x9021728592717521728386328132)) = box12112_18_gram455_run0 := by decide +kernel

private theorem box12112_18_gram455_run : box12112_18_gram454_left.bind (run row12112Orientation.signs 7 0x9021728592717521728386328132) = box12112_18_gram455_run0 :=
  box12112_18_gram455_run0_eq

private def box12112_18_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram455_run0 0 0 3 6 (4859460613018) false).map Grid.toRows)
private def box12112_18_gram455_left : Option (Grid 12) := box12112_18_gram455_leftRows.map Grid.ofRows
private theorem box12112_18_gram455_left_eq : splitChild? row12112Orientation.signs box12112_18_gram455_run0 0 0 3 6 (4859460613018) false = box12112_18_gram455_left := by decide +kernel

private def box12112_18_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram455_run0 0 0 3 6 (4859460613018) true).map Grid.toRows)
private def box12112_18_gram455_right : Option (Grid 12) := box12112_18_gram455_rightRows.map Grid.ofRows
private theorem box12112_18_gram455_right_eq : splitChild? row12112Orientation.signs box12112_18_gram455_run0 0 0 3 6 (4859460613018) true = box12112_18_gram455_right := by decide +kernel

private def box12112_18_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram455_left.bind (run row12112Orientation.signs 31 0x6310619860988096918381639052503286909063806386929582936292869071869070639271907176839183867390637063936286327632613260326130))).map Grid.toRows)
private def box12112_18_gram456_run0 : Option (Grid 12) := box12112_18_gram456_run0Rows.map Grid.ofRows
private theorem box12112_18_gram456_run0_eq : (box12112_18_gram455_left.bind (run row12112Orientation.signs 31 0x6310619860988096918381639052503286909063806386929582936292869071869070639271907176839183867390637063936286327632613260326130)) = box12112_18_gram456_run0 := by decide +kernel

private theorem box12112_18_gram456_run : box12112_18_gram455_left.bind (run row12112Orientation.signs 31 0x6310619860988096918381639052503286909063806386929582936292869071869070639271907176839183867390637063936286327632613260326130) = box12112_18_gram456_run0 :=
  box12112_18_gram456_run0_eq

def box12112_18_gram456 : Tree 12 := .close 31 0x6310619860988096918381639052503286909063806386929582936292869071869070639271907176839183867390637063936286327632613260326130
private theorem box12112_18_gram456_checked : box12112_18_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram455_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram456_run (by decide +kernel)

private def box12112_18_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram455_right.bind (run row12112Orientation.signs 18 0x806386908063869080638690907190637063936292717683918386739362613260326130))).map Grid.toRows)
private def box12112_18_gram457_run0 : Option (Grid 12) := box12112_18_gram457_run0Rows.map Grid.ofRows
private theorem box12112_18_gram457_run0_eq : (box12112_18_gram455_right.bind (run row12112Orientation.signs 18 0x806386908063869080638690907190637063936292717683918386739362613260326130)) = box12112_18_gram457_run0 := by decide +kernel

private theorem box12112_18_gram457_run : box12112_18_gram455_right.bind (run row12112Orientation.signs 18 0x806386908063869080638690907190637063936292717683918386739362613260326130) = box12112_18_gram457_run0 :=
  box12112_18_gram457_run0_eq

private def box12112_18_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram457_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram457_left : Option (Grid 12) := box12112_18_gram457_leftRows.map Grid.ofRows
private theorem box12112_18_gram457_left_eq : splitChild? row12112Orientation.signs box12112_18_gram457_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram457_left := by decide +kernel

private def box12112_18_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram457_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram457_right : Option (Grid 12) := box12112_18_gram457_rightRows.map Grid.ofRows
private theorem box12112_18_gram457_right_eq : splitChild? row12112Orientation.signs box12112_18_gram457_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram457_right := by decide +kernel

private def box12112_18_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram457_left.bind (run row12112Orientation.signs 5 0x87327291829692868632))).map Grid.toRows)
private def box12112_18_gram458_run0 : Option (Grid 12) := box12112_18_gram458_run0Rows.map Grid.ofRows
private theorem box12112_18_gram458_run0_eq : (box12112_18_gram457_left.bind (run row12112Orientation.signs 5 0x87327291829692868632)) = box12112_18_gram458_run0 := by decide +kernel

private theorem box12112_18_gram458_run : box12112_18_gram457_left.bind (run row12112Orientation.signs 5 0x87327291829692868632) = box12112_18_gram458_run0 :=
  box12112_18_gram458_run0_eq

def box12112_18_gram458 : Tree 12 := .close 5 0x87327291829692868632
private theorem box12112_18_gram458_checked : box12112_18_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram457_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram458_run (by decide +kernel)

private def box12112_18_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram457_right.bind (run row12112Orientation.signs 32 0x9164649164816480619891838163806393829362849192714031869092869065918371838163806395826582938250829562936243919271907186909286918371838163906380639362869092869063806393629071869092869183906380639382936286909286806381328690))).map Grid.toRows)
private def box12112_18_gram459_run0 : Option (Grid 12) := box12112_18_gram459_run0Rows.map Grid.ofRows
private theorem box12112_18_gram459_run0_eq : (box12112_18_gram457_right.bind (run row12112Orientation.signs 32 0x9164649164816480619891838163806393829362849192714031869092869065918371838163806395826582938250829562936243919271907186909286918371838163906380639362869092869063806393629071869092869183906380639382936286909286806381328690)) = box12112_18_gram459_run0 := by decide +kernel

private def box12112_18_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram459_run0.bind (run row12112Orientation.signs 23 0x91646491648164806198918381638063938293628491927140318690928690659183718381638063958265829382))).map Grid.toRows)
private def box12112_18_gram459_run32 : Option (Grid 12) := box12112_18_gram459_run32Rows.map Grid.ofRows
private theorem box12112_18_gram459_run32_eq : (box12112_18_gram459_run0.bind (run row12112Orientation.signs 23 0x91646491648164806198918381638063938293628491927140318690928690659183718381638063958265829382)) = box12112_18_gram459_run32 := by decide +kernel

private theorem box12112_18_gram459_run : box12112_18_gram457_right.bind (run row12112Orientation.signs 55 0x9164649164816480619891838163806393829362849192714031869092869065918371838163806395826582938250829562936243919271907186909286918371838163906380639362869092869063806393629071869092869183906380639382936286909286806381328690) = box12112_18_gram459_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0x9164649164816480619891838163806393829362849192714031869092869065918371838163806395826582938250829562936243919271907186909286918371838163906380639362869092869063806393629071869092869183906380639382936286909286806381328690 box12112_18_gram459_run0_eq (box12112_18_gram459_run32_eq)

def box12112_18_gram459 : Tree 12 := .close 55 0x9164649164816480619891838163806393829362849192714031869092869065918371838163806395826582938250829562936243919271907186909286918371838163906380639362869092869063806393629071869092869183906380639382936286909286806381328690
private theorem box12112_18_gram459_checked : box12112_18_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram457_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram459_run (by decide +kernel)

def box12112_18_gram457 : Tree 12 := .split 18 0x806386908063869080638690907190637063936292717683918386739362613260326130 2 8 (-103808708221116) box12112_18_gram458 box12112_18_gram459
private theorem box12112_18_gram457_checked : box12112_18_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram455_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram457_run box12112_18_gram457_left_eq box12112_18_gram457_right_eq box12112_18_gram458_checked box12112_18_gram459_checked

def box12112_18_gram455 : Tree 12 := .split 7 0x9021728592717521728386328132 3 6 (4859460613018) box12112_18_gram456 box12112_18_gram457
private theorem box12112_18_gram455_checked : box12112_18_gram455.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram454_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram455_run box12112_18_gram455_left_eq box12112_18_gram455_right_eq box12112_18_gram456_checked box12112_18_gram457_checked

private def box12112_18_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram454_right.bind (run row12112Orientation.signs 6 0x867376327283728190218132))).map Grid.toRows)
private def box12112_18_gram460_run0 : Option (Grid 12) := box12112_18_gram460_run0Rows.map Grid.ofRows
private theorem box12112_18_gram460_run0_eq : (box12112_18_gram454_right.bind (run row12112Orientation.signs 6 0x867376327283728190218132)) = box12112_18_gram460_run0 := by decide +kernel

private theorem box12112_18_gram460_run : box12112_18_gram454_right.bind (run row12112Orientation.signs 6 0x867376327283728190218132) = box12112_18_gram460_run0 :=
  box12112_18_gram460_run0_eq

private def box12112_18_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram460_run0 0 0 3 6 (4859460613018) false).map Grid.toRows)
private def box12112_18_gram460_left : Option (Grid 12) := box12112_18_gram460_leftRows.map Grid.ofRows
private theorem box12112_18_gram460_left_eq : splitChild? row12112Orientation.signs box12112_18_gram460_run0 0 0 3 6 (4859460613018) false = box12112_18_gram460_left := by decide +kernel

private def box12112_18_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram460_run0 0 0 3 6 (4859460613018) true).map Grid.toRows)
private def box12112_18_gram460_right : Option (Grid 12) := box12112_18_gram460_rightRows.map Grid.ofRows
private theorem box12112_18_gram460_right_eq : splitChild? row12112Orientation.signs box12112_18_gram460_run0 0 0 3 6 (4859460613018) true = box12112_18_gram460_right := by decide +kernel

private def box12112_18_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram460_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3767683b1628632653260326130))).map Grid.toRows)
private def box12112_18_gram461_run0 : Option (Grid 12) := box12112_18_gram461_run0Rows.map Grid.ofRows
private theorem box12112_18_gram461_run0_eq : (box12112_18_gram460_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3767683b1628632653260326130)) = box12112_18_gram461_run0 := by decide +kernel

private theorem box12112_18_gram461_run : box12112_18_gram460_left.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b263b372b263b3767683b1628632653260326130) = box12112_18_gram461_run0 :=
  box12112_18_gram461_run0_eq

private def box12112_18_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram461_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram461_left : Option (Grid 12) := box12112_18_gram461_leftRows.map Grid.ofRows
private theorem box12112_18_gram461_left_eq : splitChild? row12112Orientation.signs box12112_18_gram461_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram461_left := by decide +kernel

private def box12112_18_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram461_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram461_right : Option (Grid 12) := box12112_18_gram461_rightRows.map Grid.ofRows
private theorem box12112_18_gram461_right_eq : splitChild? row12112Orientation.signs box12112_18_gram461_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram461_right := by decide +kernel

private def box12112_18_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram461_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b3729362a321a194b2639182a352a251a3b79286a1949182b3728690928680638690b263906390719182b37293627032927192867283718380635382518286328132))).map Grid.toRows)
private def box12112_18_gram462_run0 : Option (Grid 12) := box12112_18_gram462_run0Rows.map Grid.ofRows
private theorem box12112_18_gram462_run0_eq : (box12112_18_gram461_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b3729362a321a194b2639182a352a251a3b79286a1949182b3728690928680638690b263906390719182b37293627032927192867283718380635382518286328132)) = box12112_18_gram462_run0 := by decide +kernel

private def box12112_18_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram462_run0.bind (run row12112Orientation.signs 13 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b372))).map Grid.toRows)
private def box12112_18_gram462_run32 : Option (Grid 12) := box12112_18_gram462_run32Rows.map Grid.ofRows
private theorem box12112_18_gram462_run32_eq : (box12112_18_gram462_run0.bind (run row12112Orientation.signs 13 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b372)) = box12112_18_gram462_run32 := by decide +kernel

private theorem box12112_18_gram462_run : box12112_18_gram461_left.bind (run row12112Orientation.signs 45 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b3729362a321a194b2639182a352a251a3b79286a1949182b3728690928680638690b263906390719182b37293627032927192867283718380635382518286328132) = box12112_18_gram462_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b3729362a321a194b2639182a352a251a3b79286a1949182b3728690928680638690b263906390719182b37293627032927192867283718380635382518286328132 box12112_18_gram462_run0_eq (box12112_18_gram462_run32_eq)

def box12112_18_gram462 : Tree 12 := .close 45 0x61a4a6b3a6536582a132a2518690a3b690638063a6536582b3729362a321a194b2639182a352a251a3b79286a1949182b3728690928680638690b263906390719182b37293627032927192867283718380635382518286328132
private theorem box12112_18_gram462_checked : box12112_18_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram461_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram462_run (by decide +kernel)

private def box12112_18_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram461_right.bind (run row12112Orientation.signs 27 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b1724021928642857283b263658253825182b37286328132))).map Grid.toRows)
private def box12112_18_gram463_run0 : Option (Grid 12) := box12112_18_gram463_run0Rows.map Grid.ofRows
private theorem box12112_18_gram463_run0_eq : (box12112_18_gram461_right.bind (run row12112Orientation.signs 27 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b1724021928642857283b263658253825182b37286328132)) = box12112_18_gram463_run0 := by decide +kernel

private theorem box12112_18_gram463_run : box12112_18_gram461_right.bind (run row12112Orientation.signs 27 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b1724021928642857283b263658253825182b37286328132) = box12112_18_gram463_run0 :=
  box12112_18_gram463_run0_eq

def box12112_18_gram463 : Tree 12 := .close 27 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b1724021928642857283b263658253825182b37286328132
private theorem box12112_18_gram463_checked : box12112_18_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram461_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram463_run (by decide +kernel)

def box12112_18_gram461 : Tree 12 := .split 16 0xb263b372b263b372b263b372b263b372b263b3767683b1628632653260326130 2 8 (-80811193547058) box12112_18_gram462 box12112_18_gram463
private theorem box12112_18_gram461_checked : box12112_18_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram460_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram461_run box12112_18_gram461_left_eq box12112_18_gram461_right_eq box12112_18_gram462_checked box12112_18_gram463_checked

private def box12112_18_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram460_right.bind (run row12112Orientation.signs 6 0xb263b3767683b16276326130))).map Grid.toRows)
private def box12112_18_gram464_run0 : Option (Grid 12) := box12112_18_gram464_run0Rows.map Grid.ofRows
private theorem box12112_18_gram464_run0_eq : (box12112_18_gram460_right.bind (run row12112Orientation.signs 6 0xb263b3767683b16276326130)) = box12112_18_gram464_run0 := by decide +kernel

private theorem box12112_18_gram464_run : box12112_18_gram460_right.bind (run row12112Orientation.signs 6 0xb263b3767683b16276326130) = box12112_18_gram464_run0 :=
  box12112_18_gram464_run0_eq

private def box12112_18_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram464_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram464_left : Option (Grid 12) := box12112_18_gram464_leftRows.map Grid.ofRows
private theorem box12112_18_gram464_left_eq : splitChild? row12112Orientation.signs box12112_18_gram464_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram464_left := by decide +kernel

private def box12112_18_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram464_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram464_right : Option (Grid 12) := box12112_18_gram464_rightRows.map Grid.ofRows
private theorem box12112_18_gram464_right_eq : splitChild? row12112Orientation.signs box12112_18_gram464_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram464_right := by decide +kernel

private def box12112_18_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram464_left.bind (run row12112Orientation.signs 9 0xb263b372b263b37292867283b263b3728632))).map Grid.toRows)
private def box12112_18_gram465_run0 : Option (Grid 12) := box12112_18_gram465_run0Rows.map Grid.ofRows
private theorem box12112_18_gram465_run0_eq : (box12112_18_gram464_left.bind (run row12112Orientation.signs 9 0xb263b372b263b37292867283b263b3728632)) = box12112_18_gram465_run0 := by decide +kernel

private theorem box12112_18_gram465_run : box12112_18_gram464_left.bind (run row12112Orientation.signs 9 0xb263b372b263b37292867283b263b3728632) = box12112_18_gram465_run0 :=
  box12112_18_gram465_run0_eq

private def box12112_18_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram465_run0 0 0 2 3 (94608635952291) false).map Grid.toRows)
private def box12112_18_gram465_left : Option (Grid 12) := box12112_18_gram465_leftRows.map Grid.ofRows
private theorem box12112_18_gram465_left_eq : splitChild? row12112Orientation.signs box12112_18_gram465_run0 0 0 2 3 (94608635952291) false = box12112_18_gram465_left := by decide +kernel

private def box12112_18_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram465_run0 0 0 2 3 (94608635952291) true).map Grid.toRows)
private def box12112_18_gram465_right : Option (Grid 12) := box12112_18_gram465_rightRows.map Grid.ofRows
private theorem box12112_18_gram465_right_eq : splitChild? row12112Orientation.signs box12112_18_gram465_run0 0 0 2 3 (94608635952291) true = box12112_18_gram465_right := by decide +kernel

private def box12112_18_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram465_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130))).map Grid.toRows)
private def box12112_18_gram466_run0 : Option (Grid 12) := box12112_18_gram466_run0Rows.map Grid.ofRows
private theorem box12112_18_gram466_run0_eq : (box12112_18_gram465_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130)) = box12112_18_gram466_run0 := by decide +kernel

private theorem box12112_18_gram466_run : box12112_18_gram465_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130) = box12112_18_gram466_run0 :=
  box12112_18_gram466_run0_eq

def box12112_18_gram466 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130
private theorem box12112_18_gram466_checked : box12112_18_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram465_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram466_run (by decide +kernel)

private def box12112_18_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram465_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b5636582538291825182b3728132513292712130))).map Grid.toRows)
private def box12112_18_gram467_run0 : Option (Grid 12) := box12112_18_gram467_run0Rows.map Grid.ofRows
private theorem box12112_18_gram467_run0_eq : (box12112_18_gram465_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b5636582538291825182b3728132513292712130)) = box12112_18_gram467_run0 := by decide +kernel

private theorem box12112_18_gram467_run : box12112_18_gram465_right.bind (run row12112Orientation.signs 15 0x21b7b1a5a19472837183b5636582538291825182b3728132513292712130) = box12112_18_gram467_run0 :=
  box12112_18_gram467_run0_eq

def box12112_18_gram467 : Tree 12 := .close 15 0x21b7b1a5a19472837183b5636582538291825182b3728132513292712130
private theorem box12112_18_gram467_checked : box12112_18_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram465_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram467_run (by decide +kernel)

def box12112_18_gram465 : Tree 12 := .split 9 0xb263b372b263b37292867283b263b3728632 2 3 (94608635952291) box12112_18_gram466 box12112_18_gram467
private theorem box12112_18_gram465_checked : box12112_18_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram464_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram465_run box12112_18_gram465_left_eq box12112_18_gram465_right_eq box12112_18_gram466_checked box12112_18_gram467_checked

private def box12112_18_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram464_right.bind (run row12112Orientation.signs 27 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b863658253825182b37286328132))).map Grid.toRows)
private def box12112_18_gram468_run0 : Option (Grid 12) := box12112_18_gram468_run0Rows.map Grid.ofRows
private theorem box12112_18_gram468_run0_eq : (box12112_18_gram464_right.bind (run row12112Orientation.signs 27 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b863658253825182b37286328132)) = box12112_18_gram468_run0 := by decide +kernel

private theorem box12112_18_gram468_run : box12112_18_gram464_right.bind (run row12112Orientation.signs 27 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b863658253825182b37286328132) = box12112_18_gram468_run0 :=
  box12112_18_gram468_run0_eq

def box12112_18_gram468 : Tree 12 := .close 27 0xb142b432b1324281843143214310b387b1a5a194b873b863b563b26391824021b38792864285b873b863658253825182b37286328132
private theorem box12112_18_gram468_checked : box12112_18_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram464_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram468_run (by decide +kernel)

def box12112_18_gram464 : Tree 12 := .split 6 0xb263b3767683b16276326130 2 8 (-80811193547058) box12112_18_gram465 box12112_18_gram468
private theorem box12112_18_gram464_checked : box12112_18_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram460_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram464_run box12112_18_gram464_left_eq box12112_18_gram464_right_eq box12112_18_gram465_checked box12112_18_gram468_checked

def box12112_18_gram460 : Tree 12 := .split 6 0x867376327283728190218132 3 6 (4859460613018) box12112_18_gram461 box12112_18_gram464
private theorem box12112_18_gram460_checked : box12112_18_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram454_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram460_run box12112_18_gram460_left_eq box12112_18_gram460_right_eq box12112_18_gram461_checked box12112_18_gram464_checked

def box12112_18_gram454 : Tree 12 := .split 0 0x0 2 8 (-92309950884087) box12112_18_gram455 box12112_18_gram460
private theorem box12112_18_gram454_checked : box12112_18_gram454.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram446_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram454_run box12112_18_gram454_left_eq box12112_18_gram454_right_eq box12112_18_gram455_checked box12112_18_gram460_checked

def box12112_18_gram446 : Tree 12 := .split 2 0x72838132 3 6 (-7036864807464) box12112_18_gram447 box12112_18_gram454
private theorem box12112_18_gram446_checked : box12112_18_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram445_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram446_run box12112_18_gram446_left_eq box12112_18_gram446_right_eq box12112_18_gram447_checked box12112_18_gram454_checked

private def box12112_18_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram445_right.bind (run row12112Orientation.signs 10 0x4321423043204385428554828421402142858132))).map Grid.toRows)
private def box12112_18_gram469_run0 : Option (Grid 12) := box12112_18_gram469_run0Rows.map Grid.ofRows
private theorem box12112_18_gram469_run0_eq : (box12112_18_gram445_right.bind (run row12112Orientation.signs 10 0x4321423043204385428554828421402142858132)) = box12112_18_gram469_run0 := by decide +kernel

private theorem box12112_18_gram469_run : box12112_18_gram445_right.bind (run row12112Orientation.signs 10 0x4321423043204385428554828421402142858132) = box12112_18_gram469_run0 :=
  box12112_18_gram469_run0_eq

def box12112_18_gram469 : Tree 12 := .close 10 0x4321423043204385428554828421402142858132
private theorem box12112_18_gram469_checked : box12112_18_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram469_run (by decide +kernel)

def box12112_18_gram445 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-69312436210029) box12112_18_gram446 box12112_18_gram469
private theorem box12112_18_gram445_checked : box12112_18_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram437_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram445_run box12112_18_gram445_left_eq box12112_18_gram445_right_eq box12112_18_gram446_checked box12112_18_gram469_checked

def box12112_18_gram437 : Tree 12 := .split 14 0x21304210321021303210213032102130321021303210213032102130 3 6 (-30829515648429) box12112_18_gram438 box12112_18_gram445
theorem box12112_18_gram437_checked : box12112_18_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram291_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram437_run box12112_18_gram437_left_eq box12112_18_gram437_right_eq box12112_18_gram438_checked box12112_18_gram445_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
