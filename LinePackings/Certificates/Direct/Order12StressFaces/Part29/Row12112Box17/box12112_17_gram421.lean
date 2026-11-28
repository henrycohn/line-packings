module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram281_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321042532130))).map Grid.toRows)
private def box12112_17_gram421_run0 : Option (Grid 12) := box12112_17_gram421_run0Rows.map Grid.ofRows
private theorem box12112_17_gram421_run0_eq : (box12112_17_gram281_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321042532130)) = box12112_17_gram421_run0 := by decide +kernel

private theorem box12112_17_gram421_run : box12112_17_gram281_right.bind (run row12112Orientation.signs 14 0x32102130421032102130321021303210213032102130321042532130) = box12112_17_gram421_run0 :=
  box12112_17_gram421_run0_eq

private def box12112_17_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram421_run0 0 0 3 6 (-31301036368788) false).map Grid.toRows)
private def box12112_17_gram421_left : Option (Grid 12) := box12112_17_gram421_leftRows.map Grid.ofRows
private theorem box12112_17_gram421_left_eq : splitChild? row12112Orientation.signs box12112_17_gram421_run0 0 0 3 6 (-31301036368788) false = box12112_17_gram421_left := by decide +kernel

private def box12112_17_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram421_run0 0 0 3 6 (-31301036368788) true).map Grid.toRows)
private def box12112_17_gram421_right : Option (Grid 12) := box12112_17_gram421_rightRows.map Grid.ofRows
private theorem box12112_17_gram421_right_eq : splitChild? row12112Orientation.signs box12112_17_gram421_run0 0 0 3 6 (-31301036368788) true = box12112_17_gram421_right := by decide +kernel

private theorem box12112_17_gram422_run : box12112_17_gram421_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram421_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram421_left

private def box12112_17_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram421_left 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram422_left : Option (Grid 12) := box12112_17_gram422_leftRows.map Grid.ofRows
private theorem box12112_17_gram422_left_eq : splitChild? row12112Orientation.signs box12112_17_gram421_left 0 0 2 8 (-68858685215995) false = box12112_17_gram422_left := by decide +kernel

private def box12112_17_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram421_left 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram422_right : Option (Grid 12) := box12112_17_gram422_rightRows.map Grid.ofRows
private theorem box12112_17_gram422_right_eq : splitChild? row12112Orientation.signs box12112_17_gram421_left 0 0 2 8 (-68858685215995) true = box12112_17_gram422_right := by decide +kernel

private def box12112_17_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram422_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_17_gram423_run0 : Option (Grid 12) := box12112_17_gram423_run0Rows.map Grid.ofRows
private theorem box12112_17_gram423_run0_eq : (box12112_17_gram422_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_17_gram423_run0 := by decide +kernel

private theorem box12112_17_gram423_run : box12112_17_gram422_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_17_gram423_run0 :=
  box12112_17_gram423_run0_eq

private def box12112_17_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram423_run0 0 0 3 6 (-55122403358506) false).map Grid.toRows)
private def box12112_17_gram423_left : Option (Grid 12) := box12112_17_gram423_leftRows.map Grid.ofRows
private theorem box12112_17_gram423_left_eq : splitChild? row12112Orientation.signs box12112_17_gram423_run0 0 0 3 6 (-55122403358506) false = box12112_17_gram423_left := by decide +kernel

private def box12112_17_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram423_run0 0 0 3 6 (-55122403358506) true).map Grid.toRows)
private def box12112_17_gram423_right : Option (Grid 12) := box12112_17_gram423_rightRows.map Grid.ofRows
private theorem box12112_17_gram423_right_eq : splitChild? row12112Orientation.signs box12112_17_gram423_run0 0 0 3 6 (-55122403358506) true = box12112_17_gram423_right := by decide +kernel

private def box12112_17_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram423_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532))).map Grid.toRows)
private def box12112_17_gram424_run0 : Option (Grid 12) := box12112_17_gram424_run0Rows.map Grid.ofRows
private theorem box12112_17_gram424_run0_eq : (box12112_17_gram423_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532)) = box12112_17_gram424_run0 := by decide +kernel

private theorem box12112_17_gram424_run : box12112_17_gram423_left.bind (run row12112Orientation.signs 6 0x829692869285956286326532) = box12112_17_gram424_run0 :=
  box12112_17_gram424_run0_eq

def box12112_17_gram424 : Tree 12 := .close 6 0x829692869285956286326532
private theorem box12112_17_gram424_checked : box12112_17_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram423_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram424_run (by decide +kernel)

private def box12112_17_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram423_right.bind (run row12112Orientation.signs 5 0x91839271867372639362))).map Grid.toRows)
private def box12112_17_gram425_run0 : Option (Grid 12) := box12112_17_gram425_run0Rows.map Grid.ofRows
private theorem box12112_17_gram425_run0_eq : (box12112_17_gram423_right.bind (run row12112Orientation.signs 5 0x91839271867372639362)) = box12112_17_gram425_run0 := by decide +kernel

private theorem box12112_17_gram425_run : box12112_17_gram423_right.bind (run row12112Orientation.signs 5 0x91839271867372639362) = box12112_17_gram425_run0 :=
  box12112_17_gram425_run0_eq

private def box12112_17_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram425_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram425_left : Option (Grid 12) := box12112_17_gram425_leftRows.map Grid.ofRows
private theorem box12112_17_gram425_left_eq : splitChild? row12112Orientation.signs box12112_17_gram425_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram425_left := by decide +kernel

private def box12112_17_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram425_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram425_right : Option (Grid 12) := box12112_17_gram425_rightRows.map Grid.ofRows
private theorem box12112_17_gram425_right_eq : splitChild? row12112Orientation.signs box12112_17_gram425_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram425_right := by decide +kernel

private def box12112_17_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram425_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_17_gram426_run0 : Option (Grid 12) := box12112_17_gram426_run0Rows.map Grid.ofRows
private theorem box12112_17_gram426_run0_eq : (box12112_17_gram425_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_17_gram426_run0 := by decide +kernel

private theorem box12112_17_gram426_run : box12112_17_gram425_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_17_gram426_run0 :=
  box12112_17_gram426_run0_eq

def box12112_17_gram426 : Tree 12 := .close 2 0x82968632
private theorem box12112_17_gram426_checked : box12112_17_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram425_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram426_run (by decide +kernel)

private def box12112_17_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram425_right.bind (run row12112Orientation.signs 17 0x82969286863292718296728391828632829686328296927192867283718391828132))).map Grid.toRows)
private def box12112_17_gram427_run0 : Option (Grid 12) := box12112_17_gram427_run0Rows.map Grid.ofRows
private theorem box12112_17_gram427_run0_eq : (box12112_17_gram425_right.bind (run row12112Orientation.signs 17 0x82969286863292718296728391828632829686328296927192867283718391828132)) = box12112_17_gram427_run0 := by decide +kernel

private theorem box12112_17_gram427_run : box12112_17_gram425_right.bind (run row12112Orientation.signs 17 0x82969286863292718296728391828632829686328296927192867283718391828132) = box12112_17_gram427_run0 :=
  box12112_17_gram427_run0_eq

def box12112_17_gram427 : Tree 12 := .close 17 0x82969286863292718296728391828632829686328296927192867283718391828132
private theorem box12112_17_gram427_checked : box12112_17_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram425_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram427_run (by decide +kernel)

def box12112_17_gram425 : Tree 12 := .split 5 0x91839271867372639362 2 8 (-91901038730147) box12112_17_gram426 box12112_17_gram427
private theorem box12112_17_gram425_checked : box12112_17_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram423_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram425_run box12112_17_gram425_left_eq box12112_17_gram425_right_eq box12112_17_gram426_checked box12112_17_gram427_checked

def box12112_17_gram423 : Tree 12 := .split 4 0x9271728386328132 3 6 (-55122403358506) box12112_17_gram424 box12112_17_gram425
private theorem box12112_17_gram423_checked : box12112_17_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram422_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram423_run box12112_17_gram423_left_eq box12112_17_gram423_right_eq box12112_17_gram424_checked box12112_17_gram425_checked

private def box12112_17_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram422_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132))).map Grid.toRows)
private def box12112_17_gram428_run0 : Option (Grid 12) := box12112_17_gram428_run0Rows.map Grid.ofRows
private theorem box12112_17_gram428_run0_eq : (box12112_17_gram422_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132)) = box12112_17_gram428_run0 := by decide +kernel

private theorem box12112_17_gram428_run : box12112_17_gram422_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132) = box12112_17_gram428_run0 :=
  box12112_17_gram428_run0_eq

def box12112_17_gram428 : Tree 12 := .close 9 0x432142304320428543818421402142858132
private theorem box12112_17_gram428_checked : box12112_17_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram428_run (by decide +kernel)

def box12112_17_gram422 : Tree 12 := .split 0 0x0 2 8 (-68858685215995) box12112_17_gram423 box12112_17_gram428
private theorem box12112_17_gram422_checked : box12112_17_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram422_run box12112_17_gram422_left_eq box12112_17_gram422_right_eq box12112_17_gram423_checked box12112_17_gram428_checked

private def box12112_17_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram421_right.bind (run row12112Orientation.signs 5 0x51325120506365326032))).map Grid.toRows)
private def box12112_17_gram429_run0 : Option (Grid 12) := box12112_17_gram429_run0Rows.map Grid.ofRows
private theorem box12112_17_gram429_run0_eq : (box12112_17_gram421_right.bind (run row12112Orientation.signs 5 0x51325120506365326032)) = box12112_17_gram429_run0 := by decide +kernel

private theorem box12112_17_gram429_run : box12112_17_gram421_right.bind (run row12112Orientation.signs 5 0x51325120506365326032) = box12112_17_gram429_run0 :=
  box12112_17_gram429_run0_eq

private def box12112_17_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram429_run0 0 0 2 8 (-68858685215995) false).map Grid.toRows)
private def box12112_17_gram429_left : Option (Grid 12) := box12112_17_gram429_leftRows.map Grid.ofRows
private theorem box12112_17_gram429_left_eq : splitChild? row12112Orientation.signs box12112_17_gram429_run0 0 0 2 8 (-68858685215995) false = box12112_17_gram429_left := by decide +kernel

private def box12112_17_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram429_run0 0 0 2 8 (-68858685215995) true).map Grid.toRows)
private def box12112_17_gram429_right : Option (Grid 12) := box12112_17_gram429_rightRows.map Grid.ofRows
private theorem box12112_17_gram429_right_eq : splitChild? row12112Orientation.signs box12112_17_gram429_run0 0 0 2 8 (-68858685215995) true = box12112_17_gram429_right := by decide +kernel

private def box12112_17_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram429_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_17_gram430_run0 : Option (Grid 12) := box12112_17_gram430_run0Rows.map Grid.ofRows
private theorem box12112_17_gram430_run0_eq : (box12112_17_gram429_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_17_gram430_run0 := by decide +kernel

private theorem box12112_17_gram430_run : box12112_17_gram429_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_17_gram430_run0 :=
  box12112_17_gram430_run0_eq

private def box12112_17_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram430_run0 0 0 3 6 (-7479669379070) false).map Grid.toRows)
private def box12112_17_gram430_left : Option (Grid 12) := box12112_17_gram430_leftRows.map Grid.ofRows
private theorem box12112_17_gram430_left_eq : splitChild? row12112Orientation.signs box12112_17_gram430_run0 0 0 3 6 (-7479669379070) false = box12112_17_gram430_left := by decide +kernel

private def box12112_17_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram430_run0 0 0 3 6 (-7479669379070) true).map Grid.toRows)
private def box12112_17_gram430_right : Option (Grid 12) := box12112_17_gram430_rightRows.map Grid.ofRows
private theorem box12112_17_gram430_right_eq : splitChild? row12112Orientation.signs box12112_17_gram430_run0 0 0 3 6 (-7479669379070) true = box12112_17_gram430_right := by decide +kernel

private def box12112_17_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram430_left.bind (run row12112Orientation.signs 5 0x91839362927172636532))).map Grid.toRows)
private def box12112_17_gram431_run0 : Option (Grid 12) := box12112_17_gram431_run0Rows.map Grid.ofRows
private theorem box12112_17_gram431_run0_eq : (box12112_17_gram430_left.bind (run row12112Orientation.signs 5 0x91839362927172636532)) = box12112_17_gram431_run0 := by decide +kernel

private theorem box12112_17_gram431_run : box12112_17_gram430_left.bind (run row12112Orientation.signs 5 0x91839362927172636532) = box12112_17_gram431_run0 :=
  box12112_17_gram431_run0_eq

private def box12112_17_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram431_run0 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram431_left : Option (Grid 12) := box12112_17_gram431_leftRows.map Grid.ofRows
private theorem box12112_17_gram431_left_eq : splitChild? row12112Orientation.signs box12112_17_gram431_run0 0 0 2 8 (-91901038730147) false = box12112_17_gram431_left := by decide +kernel

private def box12112_17_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram431_run0 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram431_right : Option (Grid 12) := box12112_17_gram431_rightRows.map Grid.ofRows
private theorem box12112_17_gram431_right_eq : splitChild? row12112Orientation.signs box12112_17_gram431_run0 0 0 2 8 (-91901038730147) true = box12112_17_gram431_right := by decide +kernel

private def box12112_17_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram431_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865265988296956292717283918386328132))).map Grid.toRows)
private def box12112_17_gram432_run0 : Option (Grid 12) := box12112_17_gram432_run0Rows.map Grid.ofRows
private theorem box12112_17_gram432_run0_eq : (box12112_17_gram431_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865265988296956292717283918386328132)) = box12112_17_gram432_run0 := by decide +kernel

private theorem box12112_17_gram432_run : box12112_17_gram431_left.bind (run row12112Orientation.signs 14 0x92868695928595829562865265988296956292717283918386328132) = box12112_17_gram432_run0 :=
  box12112_17_gram432_run0_eq

def box12112_17_gram432 : Tree 12 := .close 14 0x92868695928595829562865265988296956292717283918386328132
private theorem box12112_17_gram432_checked : box12112_17_gram432.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram431_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram432_run (by decide +kernel)

private def box12112_17_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram431_right.bind (run row12112Orientation.signs 4 0x7032728371838132))).map Grid.toRows)
private def box12112_17_gram433_run0 : Option (Grid 12) := box12112_17_gram433_run0Rows.map Grid.ofRows
private theorem box12112_17_gram433_run0_eq : (box12112_17_gram431_right.bind (run row12112Orientation.signs 4 0x7032728371838132)) = box12112_17_gram433_run0 := by decide +kernel

private theorem box12112_17_gram433_run : box12112_17_gram431_right.bind (run row12112Orientation.signs 4 0x7032728371838132) = box12112_17_gram433_run0 :=
  box12112_17_gram433_run0_eq

private def box12112_17_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram433_run0 0 0 3 6 (-19390352873929) false).map Grid.toRows)
private def box12112_17_gram433_left : Option (Grid 12) := box12112_17_gram433_leftRows.map Grid.ofRows
private theorem box12112_17_gram433_left_eq : splitChild? row12112Orientation.signs box12112_17_gram433_run0 0 0 3 6 (-19390352873929) false = box12112_17_gram433_left := by decide +kernel

private def box12112_17_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram433_run0 0 0 3 6 (-19390352873929) true).map Grid.toRows)
private def box12112_17_gram433_right : Option (Grid 12) := box12112_17_gram433_rightRows.map Grid.ofRows
private theorem box12112_17_gram433_right_eq : splitChild? row12112Orientation.signs box12112_17_gram433_run0 0 0 3 6 (-19390352873929) true = box12112_17_gram433_right := by decide +kernel

private def box12112_17_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram433_left.bind (run row12112Orientation.signs 32 0x9164649164818690648091806198908681638063849190718690806391829082906292719071869092868063918290628690928680639062869092869063806393629271907186909286906380639182936286909286906380639362927190718690906391829362927190719286806391829062863261309286867386327632613260326130))).map Grid.toRows)
private def box12112_17_gram434_run0 : Option (Grid 12) := box12112_17_gram434_run0Rows.map Grid.ofRows
private theorem box12112_17_gram434_run0_eq : (box12112_17_gram433_left.bind (run row12112Orientation.signs 32 0x9164649164818690648091806198908681638063849190718690806391829082906292719071869092868063918290628690928680639062869092869063806393629271907186909286906380639182936286909286906380639362927190718690906391829362927190719286806391829062863261309286867386327632613260326130)) = box12112_17_gram434_run0 := by decide +kernel

private def box12112_17_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram434_run0.bind (run row12112Orientation.signs 32 0x91646491648186906480918061989086816380638491907186908063918290829062927190718690928680639182906286909286806390628690928690638063936292719071))).map Grid.toRows)
private def box12112_17_gram434_run32 : Option (Grid 12) := box12112_17_gram434_run32Rows.map Grid.ofRows
private theorem box12112_17_gram434_run32_eq : (box12112_17_gram434_run0.bind (run row12112Orientation.signs 32 0x91646491648186906480918061989086816380638491907186908063918290829062927190718690928680639182906286909286806390628690928690638063936292719071)) = box12112_17_gram434_run32 := by decide +kernel

private def box12112_17_gram434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram434_run32.bind (run row12112Orientation.signs 3 0x916464916481))).map Grid.toRows)
private def box12112_17_gram434_run64 : Option (Grid 12) := box12112_17_gram434_run64Rows.map Grid.ofRows
private theorem box12112_17_gram434_run64_eq : (box12112_17_gram434_run32.bind (run row12112Orientation.signs 3 0x916464916481)) = box12112_17_gram434_run64 := by decide +kernel

private theorem box12112_17_gram434_run : box12112_17_gram433_left.bind (run row12112Orientation.signs 67 0x9164649164818690648091806198908681638063849190718690806391829082906292719071869092868063918290628690928680639062869092869063806393629271907186909286906380639182936286909286906380639362927190718690906391829362927190719286806391829062863261309286867386327632613260326130) = box12112_17_gram434_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0x9164649164818690648091806198908681638063849190718690806391829082906292719071869092868063918290628690928680639062869092869063806393629271907186909286906380639182936286909286906380639362927190718690906391829362927190719286806391829062863261309286867386327632613260326130 box12112_17_gram434_run0_eq (run_from_eq row12112Orientation.signs 32 3 0x91646491648186906480918061989086816380638491907186908063918290829062927190718690928680639182906286909286806390628690928690638063936292719071 box12112_17_gram434_run32_eq (box12112_17_gram434_run64_eq))

def box12112_17_gram434 : Tree 12 := .close 67 0x9164649164818690648091806198908681638063849190718690806391829082906292719071869092868063918290628690928680639062869092869063806393629271907186909286906380639182936286909286906380639362927190718690906391829362927190719286806391829062863261309286867386327632613260326130
private theorem box12112_17_gram434_checked : box12112_17_gram434.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram433_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram434_run (by decide +kernel)

private def box12112_17_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram433_right.bind (run row12112Orientation.signs 3 0x613086737632))).map Grid.toRows)
private def box12112_17_gram435_run0 : Option (Grid 12) := box12112_17_gram435_run0Rows.map Grid.ofRows
private theorem box12112_17_gram435_run0_eq : (box12112_17_gram433_right.bind (run row12112Orientation.signs 3 0x613086737632)) = box12112_17_gram435_run0 := by decide +kernel

private theorem box12112_17_gram435_run : box12112_17_gram433_right.bind (run row12112Orientation.signs 3 0x613086737632) = box12112_17_gram435_run0 :=
  box12112_17_gram435_run0_eq

private def box12112_17_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram435_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram435_left : Option (Grid 12) := box12112_17_gram435_leftRows.map Grid.ofRows
private theorem box12112_17_gram435_left_eq : splitChild? row12112Orientation.signs box12112_17_gram435_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram435_left := by decide +kernel

private def box12112_17_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram435_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram435_right : Option (Grid 12) := box12112_17_gram435_rightRows.map Grid.ofRows
private theorem box12112_17_gram435_right_eq : splitChild? row12112Orientation.signs box12112_17_gram435_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram435_right := by decide +kernel

private def box12112_17_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram435_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032))).map Grid.toRows)
private def box12112_17_gram436_run0 : Option (Grid 12) := box12112_17_gram436_run0Rows.map Grid.ofRows
private theorem box12112_17_gram436_run0_eq : (box12112_17_gram435_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032)) = box12112_17_gram436_run0 := by decide +kernel

private theorem box12112_17_gram436_run : box12112_17_gram435_left.bind (run row12112Orientation.signs 15 0x619464838491439186909182908290629271907190219286863281328032) = box12112_17_gram436_run0 :=
  box12112_17_gram436_run0_eq

def box12112_17_gram436 : Tree 12 := .close 15 0x619464838491439186909182908290629271907190219286863281328032
private theorem box12112_17_gram436_checked : box12112_17_gram436.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram435_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram436_run (by decide +kernel)

private def box12112_17_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram435_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132))).map Grid.toRows)
private def box12112_17_gram437_run0 : Option (Grid 12) := box12112_17_gram437_run0Rows.map Grid.ofRows
private theorem box12112_17_gram437_run0_eq : (box12112_17_gram435_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132)) = box12112_17_gram437_run0 := by decide +kernel

private theorem box12112_17_gram437_run : box12112_17_gram435_right.bind (run row12112Orientation.signs 9 0x436264324281843143214310402142858132) = box12112_17_gram437_run0 :=
  box12112_17_gram437_run0_eq

def box12112_17_gram437 : Tree 12 := .close 9 0x436264324281843143214310402142858132
private theorem box12112_17_gram437_checked : box12112_17_gram437.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram435_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram437_run (by decide +kernel)

def box12112_17_gram435 : Tree 12 := .split 3 0x613086737632 2 8 (-80379861973071) box12112_17_gram436 box12112_17_gram437
private theorem box12112_17_gram435_checked : box12112_17_gram435.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram433_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram435_run box12112_17_gram435_left_eq box12112_17_gram435_right_eq box12112_17_gram436_checked box12112_17_gram437_checked

def box12112_17_gram433 : Tree 12 := .split 4 0x7032728371838132 3 6 (-19390352873929) box12112_17_gram434 box12112_17_gram435
private theorem box12112_17_gram433_checked : box12112_17_gram433.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram431_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram433_run box12112_17_gram433_left_eq box12112_17_gram433_right_eq box12112_17_gram434_checked box12112_17_gram435_checked

def box12112_17_gram431 : Tree 12 := .split 5 0x91839362927172636532 2 8 (-91901038730147) box12112_17_gram432 box12112_17_gram433
private theorem box12112_17_gram431_checked : box12112_17_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram430_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram431_run box12112_17_gram431_left_eq box12112_17_gram431_right_eq box12112_17_gram432_checked box12112_17_gram433_checked

private theorem box12112_17_gram438_run : box12112_17_gram430_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram430_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram430_right

private def box12112_17_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram430_right 0 0 2 8 (-91901038730147) false).map Grid.toRows)
private def box12112_17_gram438_left : Option (Grid 12) := box12112_17_gram438_leftRows.map Grid.ofRows
private theorem box12112_17_gram438_left_eq : splitChild? row12112Orientation.signs box12112_17_gram430_right 0 0 2 8 (-91901038730147) false = box12112_17_gram438_left := by decide +kernel

private def box12112_17_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram430_right 0 0 2 8 (-91901038730147) true).map Grid.toRows)
private def box12112_17_gram438_right : Option (Grid 12) := box12112_17_gram438_rightRows.map Grid.ofRows
private theorem box12112_17_gram438_right_eq : splitChild? row12112Orientation.signs box12112_17_gram430_right 0 0 2 8 (-91901038730147) true = box12112_17_gram438_right := by decide +kernel

private def box12112_17_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram438_left.bind (run row12112Orientation.signs 5 0x90219271728386328132))).map Grid.toRows)
private def box12112_17_gram439_run0 : Option (Grid 12) := box12112_17_gram439_run0Rows.map Grid.ofRows
private theorem box12112_17_gram439_run0_eq : (box12112_17_gram438_left.bind (run row12112Orientation.signs 5 0x90219271728386328132)) = box12112_17_gram439_run0 := by decide +kernel

private theorem box12112_17_gram439_run : box12112_17_gram438_left.bind (run row12112Orientation.signs 5 0x90219271728386328132) = box12112_17_gram439_run0 :=
  box12112_17_gram439_run0_eq

private def box12112_17_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram439_run0 0 0 3 6 (4431014115789) false).map Grid.toRows)
private def box12112_17_gram439_left : Option (Grid 12) := box12112_17_gram439_leftRows.map Grid.ofRows
private theorem box12112_17_gram439_left_eq : splitChild? row12112Orientation.signs box12112_17_gram439_run0 0 0 3 6 (4431014115789) false = box12112_17_gram439_left := by decide +kernel

private def box12112_17_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram439_run0 0 0 3 6 (4431014115789) true).map Grid.toRows)
private def box12112_17_gram439_right : Option (Grid 12) := box12112_17_gram439_rightRows.map Grid.ofRows
private theorem box12112_17_gram439_right_eq : splitChild? row12112Orientation.signs box12112_17_gram439_run0 0 0 3 6 (4431014115789) true = box12112_17_gram439_right := by decide +kernel

private def box12112_17_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram439_left.bind (run row12112Orientation.signs 32 0x63106198609880969086918381638063936292719071903186909286918390638063936286909286806390718690706392719071768391838673726390637063936286327632613260326130))).map Grid.toRows)
private def box12112_17_gram440_run0 : Option (Grid 12) := box12112_17_gram440_run0Rows.map Grid.ofRows
private theorem box12112_17_gram440_run0_eq : (box12112_17_gram439_left.bind (run row12112Orientation.signs 32 0x63106198609880969086918381638063936292719071903186909286918390638063936286909286806390718690706392719071768391838673726390637063936286327632613260326130)) = box12112_17_gram440_run0 := by decide +kernel

private def box12112_17_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram440_run0.bind (run row12112Orientation.signs 6 0x631061986098809690869183))).map Grid.toRows)
private def box12112_17_gram440_run32 : Option (Grid 12) := box12112_17_gram440_run32Rows.map Grid.ofRows
private theorem box12112_17_gram440_run32_eq : (box12112_17_gram440_run0.bind (run row12112Orientation.signs 6 0x631061986098809690869183)) = box12112_17_gram440_run32 := by decide +kernel

private theorem box12112_17_gram440_run : box12112_17_gram439_left.bind (run row12112Orientation.signs 38 0x63106198609880969086918381638063936292719071903186909286918390638063936286909286806390718690706392719071768391838673726390637063936286327632613260326130) = box12112_17_gram440_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x63106198609880969086918381638063936292719071903186909286918390638063936286909286806390718690706392719071768391838673726390637063936286327632613260326130 box12112_17_gram440_run0_eq (box12112_17_gram440_run32_eq)

def box12112_17_gram440 : Tree 12 := .close 38 0x63106198609880969086918381638063936292719071903186909286918390638063936286909286806390718690706392719071768391838673726390637063936286327632613260326130
private theorem box12112_17_gram440_checked : box12112_17_gram440.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram439_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram440_run (by decide +kernel)

private def box12112_17_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram439_right.bind (run row12112Orientation.signs 21 0x806386908063869080638690806386908063869090717063927176839183867390639362613260326130))).map Grid.toRows)
private def box12112_17_gram441_run0 : Option (Grid 12) := box12112_17_gram441_run0Rows.map Grid.ofRows
private theorem box12112_17_gram441_run0_eq : (box12112_17_gram439_right.bind (run row12112Orientation.signs 21 0x806386908063869080638690806386908063869090717063927176839183867390639362613260326130)) = box12112_17_gram441_run0 := by decide +kernel

private theorem box12112_17_gram441_run : box12112_17_gram439_right.bind (run row12112Orientation.signs 21 0x806386908063869080638690806386908063869090717063927176839183867390639362613260326130) = box12112_17_gram441_run0 :=
  box12112_17_gram441_run0_eq

private def box12112_17_gram441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram441_run0 0 0 2 8 (-103422215487223) false).map Grid.toRows)
private def box12112_17_gram441_left : Option (Grid 12) := box12112_17_gram441_leftRows.map Grid.ofRows
private theorem box12112_17_gram441_left_eq : splitChild? row12112Orientation.signs box12112_17_gram441_run0 0 0 2 8 (-103422215487223) false = box12112_17_gram441_left := by decide +kernel

private def box12112_17_gram441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram441_run0 0 0 2 8 (-103422215487223) true).map Grid.toRows)
private def box12112_17_gram441_right : Option (Grid 12) := box12112_17_gram441_rightRows.map Grid.ofRows
private theorem box12112_17_gram441_right_eq : splitChild? row12112Orientation.signs box12112_17_gram441_run0 0 0 2 8 (-103422215487223) true = box12112_17_gram441_right := by decide +kernel

private def box12112_17_gram442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram441_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632))).map Grid.toRows)
private def box12112_17_gram442_run0 : Option (Grid 12) := box12112_17_gram442_run0Rows.map Grid.ofRows
private theorem box12112_17_gram442_run0_eq : (box12112_17_gram441_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632)) = box12112_17_gram442_run0 := by decide +kernel

private theorem box12112_17_gram442_run : box12112_17_gram441_left.bind (run row12112Orientation.signs 7 0x9862863292718296928672838632) = box12112_17_gram442_run0 :=
  box12112_17_gram442_run0_eq

def box12112_17_gram442 : Tree 12 := .close 7 0x9862863292718296928672838632
private theorem box12112_17_gram442_checked : box12112_17_gram442.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram441_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram442_run (by decide +kernel)

private def box12112_17_gram443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram441_right.bind (run row12112Orientation.signs 32 0x6194648384914321869091838163806393829082936290524391927190718690928691838163906380639582938250829362927186909286726380639071869091839063806393628690928690638063938281328690))).map Grid.toRows)
private def box12112_17_gram443_run0 : Option (Grid 12) := box12112_17_gram443_run0Rows.map Grid.ofRows
private theorem box12112_17_gram443_run0_eq : (box12112_17_gram441_right.bind (run row12112Orientation.signs 32 0x6194648384914321869091838163806393829082936290524391927190718690928691838163906380639582938250829362927186909286726380639071869091839063806393628690928690638063938281328690)) = box12112_17_gram443_run0 := by decide +kernel

private def box12112_17_gram443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram443_run0.bind (run row12112Orientation.signs 11 0x61946483849143218690918381638063938290829362))).map Grid.toRows)
private def box12112_17_gram443_run32 : Option (Grid 12) := box12112_17_gram443_run32Rows.map Grid.ofRows
private theorem box12112_17_gram443_run32_eq : (box12112_17_gram443_run0.bind (run row12112Orientation.signs 11 0x61946483849143218690918381638063938290829362)) = box12112_17_gram443_run32 := by decide +kernel

private theorem box12112_17_gram443_run : box12112_17_gram441_right.bind (run row12112Orientation.signs 43 0x6194648384914321869091838163806393829082936290524391927190718690928691838163906380639582938250829362927186909286726380639071869091839063806393628690928690638063938281328690) = box12112_17_gram443_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x6194648384914321869091838163806393829082936290524391927190718690928691838163906380639582938250829362927186909286726380639071869091839063806393628690928690638063938281328690 box12112_17_gram443_run0_eq (box12112_17_gram443_run32_eq)

def box12112_17_gram443 : Tree 12 := .close 43 0x6194648384914321869091838163806393829082936290524391927190718690928691838163906380639582938250829362927186909286726380639071869091839063806393628690928690638063938281328690
private theorem box12112_17_gram443_checked : box12112_17_gram443.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram441_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram443_run (by decide +kernel)

def box12112_17_gram441 : Tree 12 := .split 21 0x806386908063869080638690806386908063869090717063927176839183867390639362613260326130 2 8 (-103422215487223) box12112_17_gram442 box12112_17_gram443
private theorem box12112_17_gram441_checked : box12112_17_gram441.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram439_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram441_run box12112_17_gram441_left_eq box12112_17_gram441_right_eq box12112_17_gram442_checked box12112_17_gram443_checked

def box12112_17_gram439 : Tree 12 := .split 5 0x90219271728386328132 3 6 (4431014115789) box12112_17_gram440 box12112_17_gram441
private theorem box12112_17_gram439_checked : box12112_17_gram439.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram438_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram439_run box12112_17_gram439_left_eq box12112_17_gram439_right_eq box12112_17_gram440_checked box12112_17_gram441_checked

private def box12112_17_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram438_right.bind (run row12112Orientation.signs 5 0x86737632728372818132))).map Grid.toRows)
private def box12112_17_gram444_run0 : Option (Grid 12) := box12112_17_gram444_run0Rows.map Grid.ofRows
private theorem box12112_17_gram444_run0_eq : (box12112_17_gram438_right.bind (run row12112Orientation.signs 5 0x86737632728372818132)) = box12112_17_gram444_run0 := by decide +kernel

private theorem box12112_17_gram444_run : box12112_17_gram438_right.bind (run row12112Orientation.signs 5 0x86737632728372818132) = box12112_17_gram444_run0 :=
  box12112_17_gram444_run0_eq

private def box12112_17_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram444_run0 0 0 3 6 (4431014115789) false).map Grid.toRows)
private def box12112_17_gram444_left : Option (Grid 12) := box12112_17_gram444_leftRows.map Grid.ofRows
private theorem box12112_17_gram444_left_eq : splitChild? row12112Orientation.signs box12112_17_gram444_run0 0 0 3 6 (4431014115789) false = box12112_17_gram444_left := by decide +kernel

private def box12112_17_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram444_run0 0 0 3 6 (4431014115789) true).map Grid.toRows)
private def box12112_17_gram444_right : Option (Grid 12) := box12112_17_gram444_rightRows.map Grid.ofRows
private theorem box12112_17_gram444_right_eq : splitChild? row12112Orientation.signs box12112_17_gram444_run0 0 0 3 6 (4431014115789) true = box12112_17_gram444_right := by decide +kernel

private def box12112_17_gram445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram444_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3767683b16286326130))).map Grid.toRows)
private def box12112_17_gram445_run0 : Option (Grid 12) := box12112_17_gram445_run0Rows.map Grid.ofRows
private theorem box12112_17_gram445_run0_eq : (box12112_17_gram444_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3767683b16286326130)) = box12112_17_gram445_run0 := by decide +kernel

private theorem box12112_17_gram445_run : box12112_17_gram444_left.bind (run row12112Orientation.signs 8 0xb263b372b263b3767683b16286326130) = box12112_17_gram445_run0 :=
  box12112_17_gram445_run0_eq

private def box12112_17_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram445_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram445_left : Option (Grid 12) := box12112_17_gram445_leftRows.map Grid.ofRows
private theorem box12112_17_gram445_left_eq : splitChild? row12112Orientation.signs box12112_17_gram445_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram445_left := by decide +kernel

private def box12112_17_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram445_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram445_right : Option (Grid 12) := box12112_17_gram445_rightRows.map Grid.ofRows
private theorem box12112_17_gram445_right_eq : splitChild? row12112Orientation.signs box12112_17_gram445_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram445_right := by decide +kernel

private def box12112_17_gram446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram445_left.bind (run row12112Orientation.signs 24 0x61a4a6b3a653a132a3b6a6536582b372a321a3b7b263b372a352a251a194b2639182b372928672835382518286328132))).map Grid.toRows)
private def box12112_17_gram446_run0 : Option (Grid 12) := box12112_17_gram446_run0Rows.map Grid.ofRows
private theorem box12112_17_gram446_run0_eq : (box12112_17_gram445_left.bind (run row12112Orientation.signs 24 0x61a4a6b3a653a132a3b6a6536582b372a321a3b7b263b372a352a251a194b2639182b372928672835382518286328132)) = box12112_17_gram446_run0 := by decide +kernel

private theorem box12112_17_gram446_run : box12112_17_gram445_left.bind (run row12112Orientation.signs 24 0x61a4a6b3a653a132a3b6a6536582b372a321a3b7b263b372a352a251a194b2639182b372928672835382518286328132) = box12112_17_gram446_run0 :=
  box12112_17_gram446_run0_eq

def box12112_17_gram446 : Tree 12 := .close 24 0x61a4a6b3a653a132a3b6a6536582b372a321a3b7b263b372a352a251a194b2639182b372928672835382518286328132
private theorem box12112_17_gram446_checked : box12112_17_gram446.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram445_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram446_run (by decide +kernel)

private def box12112_17_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram445_right.bind (run row12112Orientation.signs 28 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b17240219286428572837183b263658253825182b37286328132))).map Grid.toRows)
private def box12112_17_gram447_run0 : Option (Grid 12) := box12112_17_gram447_run0Rows.map Grid.ofRows
private theorem box12112_17_gram447_run0_eq : (box12112_17_gram445_right.bind (run row12112Orientation.signs 28 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b17240219286428572837183b263658253825182b37286328132)) = box12112_17_gram447_run0 := by decide +kernel

private theorem box12112_17_gram447_run : box12112_17_gram445_right.bind (run row12112Orientation.signs 28 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b17240219286428572837183b263658253825182b37286328132) = box12112_17_gram447_run0 :=
  box12112_17_gram447_run0_eq

def box12112_17_gram447 : Tree 12 := .close 28 0xb142b4324281843143214310b387b1a5a194b873b863b563b2639182b372b17240219286428572837183b263658253825182b37286328132
private theorem box12112_17_gram447_checked : box12112_17_gram447.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram445_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram447_run (by decide +kernel)

def box12112_17_gram445 : Tree 12 := .split 8 0xb263b372b263b3767683b16286326130 2 8 (-80379861973071) box12112_17_gram446 box12112_17_gram447
private theorem box12112_17_gram445_checked : box12112_17_gram445.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram444_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram445_run box12112_17_gram445_left_eq box12112_17_gram445_right_eq box12112_17_gram446_checked box12112_17_gram447_checked

private def box12112_17_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram444_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b3767683b16276326130))).map Grid.toRows)
private def box12112_17_gram448_run0 : Option (Grid 12) := box12112_17_gram448_run0Rows.map Grid.ofRows
private theorem box12112_17_gram448_run0_eq : (box12112_17_gram444_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b3767683b16276326130)) = box12112_17_gram448_run0 := by decide +kernel

private theorem box12112_17_gram448_run : box12112_17_gram444_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b3767683b16276326130) = box12112_17_gram448_run0 :=
  box12112_17_gram448_run0_eq

private def box12112_17_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram448_run0 0 0 2 8 (-80379861973071) false).map Grid.toRows)
private def box12112_17_gram448_left : Option (Grid 12) := box12112_17_gram448_leftRows.map Grid.ofRows
private theorem box12112_17_gram448_left_eq : splitChild? row12112Orientation.signs box12112_17_gram448_run0 0 0 2 8 (-80379861973071) false = box12112_17_gram448_left := by decide +kernel

private def box12112_17_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram448_run0 0 0 2 8 (-80379861973071) true).map Grid.toRows)
private def box12112_17_gram448_right : Option (Grid 12) := box12112_17_gram448_rightRows.map Grid.ofRows
private theorem box12112_17_gram448_right_eq : splitChild? row12112Orientation.signs box12112_17_gram448_run0 0 0 2 8 (-80379861973071) true = box12112_17_gram448_right := by decide +kernel

private def box12112_17_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram448_left.bind (run row12112Orientation.signs 3 0x928672838632))).map Grid.toRows)
private def box12112_17_gram449_run0 : Option (Grid 12) := box12112_17_gram449_run0Rows.map Grid.ofRows
private theorem box12112_17_gram449_run0_eq : (box12112_17_gram448_left.bind (run row12112Orientation.signs 3 0x928672838632)) = box12112_17_gram449_run0 := by decide +kernel

private theorem box12112_17_gram449_run : box12112_17_gram448_left.bind (run row12112Orientation.signs 3 0x928672838632) = box12112_17_gram449_run0 :=
  box12112_17_gram449_run0_eq

private def box12112_17_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram449_run0 0 0 2 3 (94229476906131) false).map Grid.toRows)
private def box12112_17_gram449_left : Option (Grid 12) := box12112_17_gram449_leftRows.map Grid.ofRows
private theorem box12112_17_gram449_left_eq : splitChild? row12112Orientation.signs box12112_17_gram449_run0 0 0 2 3 (94229476906131) false = box12112_17_gram449_left := by decide +kernel

private def box12112_17_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram449_run0 0 0 2 3 (94229476906131) true).map Grid.toRows)
private def box12112_17_gram449_right : Option (Grid 12) := box12112_17_gram449_rightRows.map Grid.ofRows
private theorem box12112_17_gram449_right_eq : splitChild? row12112Orientation.signs box12112_17_gram449_run0 0 0 2 3 (94229476906131) true = box12112_17_gram449_right := by decide +kernel

private def box12112_17_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram449_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130))).map Grid.toRows)
private def box12112_17_gram450_run0 : Option (Grid 12) := box12112_17_gram450_run0Rows.map Grid.ofRows
private theorem box12112_17_gram450_run0_eq : (box12112_17_gram449_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130)) = box12112_17_gram450_run0 := by decide +kernel

private theorem box12112_17_gram450_run : box12112_17_gram449_left.bind (run row12112Orientation.signs 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130) = box12112_17_gram450_run0 :=
  box12112_17_gram450_run0_eq

def box12112_17_gram450 : Tree 12 := .close 14 0xb1a5a194b5636582538291825182b372b17286328132713251322130
private theorem box12112_17_gram450_checked : box12112_17_gram450.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram449_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram450_run (by decide +kernel)

private def box12112_17_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram449_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37293628632813251329271))).map Grid.toRows)
private def box12112_17_gram451_run0 : Option (Grid 12) := box12112_17_gram451_run0Rows.map Grid.ofRows
private theorem box12112_17_gram451_run0_eq : (box12112_17_gram449_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37293628632813251329271)) = box12112_17_gram451_run0 := by decide +kernel

private theorem box12112_17_gram451_run : box12112_17_gram449_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194728391837183b563b263658253825182b37293628632813251329271) = box12112_17_gram451_run0 :=
  box12112_17_gram451_run0_eq

def box12112_17_gram451 : Tree 12 := .close 17 0x21b7b1a5a194728391837183b563b263658253825182b37293628632813251329271
private theorem box12112_17_gram451_checked : box12112_17_gram451.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram449_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram451_run (by decide +kernel)

def box12112_17_gram449 : Tree 12 := .split 3 0x928672838632 2 3 (94229476906131) box12112_17_gram450 box12112_17_gram451
private theorem box12112_17_gram449_checked : box12112_17_gram449.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram448_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram449_run box12112_17_gram449_left_eq box12112_17_gram449_right_eq box12112_17_gram450_checked box12112_17_gram451_checked

private def box12112_17_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram448_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b38792867183b873b863658253825182b37286328132))).map Grid.toRows)
private def box12112_17_gram452_run0 : Option (Grid 12) := box12112_17_gram452_run0Rows.map Grid.ofRows
private theorem box12112_17_gram452_run0_eq : (box12112_17_gram448_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b38792867183b873b863658253825182b37286328132)) = box12112_17_gram452_run0 := by decide +kernel

private theorem box12112_17_gram452_run : box12112_17_gram448_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b38792867183b873b863658253825182b37286328132) = box12112_17_gram452_run0 :=
  box12112_17_gram452_run0_eq

def box12112_17_gram452 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b38792867183b873b863658253825182b37286328132
private theorem box12112_17_gram452_checked : box12112_17_gram452.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram448_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram452_run (by decide +kernel)

def box12112_17_gram448 : Tree 12 := .split 10 0xb263b372b263b372b263b3767683b16276326130 2 8 (-80379861973071) box12112_17_gram449 box12112_17_gram452
private theorem box12112_17_gram448_checked : box12112_17_gram448.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram444_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram448_run box12112_17_gram448_left_eq box12112_17_gram448_right_eq box12112_17_gram449_checked box12112_17_gram452_checked

def box12112_17_gram444 : Tree 12 := .split 5 0x86737632728372818132 3 6 (4431014115789) box12112_17_gram445 box12112_17_gram448
private theorem box12112_17_gram444_checked : box12112_17_gram444.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram438_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram444_run box12112_17_gram444_left_eq box12112_17_gram444_right_eq box12112_17_gram445_checked box12112_17_gram448_checked

def box12112_17_gram438 : Tree 12 := .split 0 0x0 2 8 (-91901038730147) box12112_17_gram439 box12112_17_gram444
private theorem box12112_17_gram438_checked : box12112_17_gram438.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram430_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram438_run box12112_17_gram438_left_eq box12112_17_gram438_right_eq box12112_17_gram439_checked box12112_17_gram444_checked

def box12112_17_gram430 : Tree 12 := .split 2 0x72838132 3 6 (-7479669379070) box12112_17_gram431 box12112_17_gram438
private theorem box12112_17_gram430_checked : box12112_17_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram429_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram430_run box12112_17_gram430_left_eq box12112_17_gram430_right_eq box12112_17_gram431_checked box12112_17_gram438_checked

private def box12112_17_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram429_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132))).map Grid.toRows)
private def box12112_17_gram453_run0 : Option (Grid 12) := box12112_17_gram453_run0Rows.map Grid.ofRows
private theorem box12112_17_gram453_run0_eq : (box12112_17_gram429_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132)) = box12112_17_gram453_run0 := by decide +kernel

private theorem box12112_17_gram453_run : box12112_17_gram429_right.bind (run row12112Orientation.signs 9 0x432142304320428543818421402142858132) = box12112_17_gram453_run0 :=
  box12112_17_gram453_run0_eq

def box12112_17_gram453 : Tree 12 := .close 9 0x432142304320428543818421402142858132
private theorem box12112_17_gram453_checked : box12112_17_gram453.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram429_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram453_run (by decide +kernel)

def box12112_17_gram429 : Tree 12 := .split 5 0x51325120506365326032 2 8 (-68858685215995) box12112_17_gram430 box12112_17_gram453
private theorem box12112_17_gram429_checked : box12112_17_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram421_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram429_run box12112_17_gram429_left_eq box12112_17_gram429_right_eq box12112_17_gram430_checked box12112_17_gram453_checked

def box12112_17_gram421 : Tree 12 := .split 14 0x32102130421032102130321021303210213032102130321042532130 3 6 (-31301036368788) box12112_17_gram422 box12112_17_gram429
theorem box12112_17_gram421_checked : box12112_17_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram421_run box12112_17_gram421_left_eq box12112_17_gram421_right_eq box12112_17_gram422_checked box12112_17_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
