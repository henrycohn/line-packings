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
private def box12112_18_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram375_left.bind (run row12112Orientation.signs 3 0x726350636532))).map Grid.toRows)
private def box12112_18_gram376_run0 : Option (Grid 12) := box12112_18_gram376_run0Rows.map Grid.ofRows
private theorem box12112_18_gram376_run0_eq : (box12112_18_gram375_left.bind (run row12112Orientation.signs 3 0x726350636532)) = box12112_18_gram376_run0 := by decide +kernel

private theorem box12112_18_gram376_run : box12112_18_gram375_left.bind (run row12112Orientation.signs 3 0x726350636532) = box12112_18_gram376_run0 :=
  box12112_18_gram376_run0_eq

private def box12112_18_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram376_run0 0 0 2 8 (-92309950884087) false).map Grid.toRows)
private def box12112_18_gram376_left : Option (Grid 12) := box12112_18_gram376_leftRows.map Grid.ofRows
private theorem box12112_18_gram376_left_eq : splitChild? row12112Orientation.signs box12112_18_gram376_run0 0 0 2 8 (-92309950884087) false = box12112_18_gram376_left := by decide +kernel

private def box12112_18_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram376_run0 0 0 2 8 (-92309950884087) true).map Grid.toRows)
private def box12112_18_gram376_right : Option (Grid 12) := box12112_18_gram376_rightRows.map Grid.ofRows
private theorem box12112_18_gram376_right_eq : splitChild? row12112Orientation.signs box12112_18_gram376_run0 0 0 2 8 (-92309950884087) true = box12112_18_gram376_right := by decide +kernel

private def box12112_18_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram376_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_18_gram377_run0 : Option (Grid 12) := box12112_18_gram377_run0Rows.map Grid.ofRows
private theorem box12112_18_gram377_run0_eq : (box12112_18_gram376_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_18_gram377_run0 := by decide +kernel

private theorem box12112_18_gram377_run : box12112_18_gram376_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_18_gram377_run0 :=
  box12112_18_gram377_run0_eq

private def box12112_18_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram377_run0 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram377_left : Option (Grid 12) := box12112_18_gram377_leftRows.map Grid.ofRows
private theorem box12112_18_gram377_left_eq : splitChild? row12112Orientation.signs box12112_18_gram377_run0 0 0 2 3 (71772893514652) false = box12112_18_gram377_left := by decide +kernel

private def box12112_18_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram377_run0 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram377_right : Option (Grid 12) := box12112_18_gram377_rightRows.map Grid.ofRows
private theorem box12112_18_gram377_right_eq : splitChild? row12112Orientation.signs box12112_18_gram377_run0 0 0 2 3 (71772893514652) true = box12112_18_gram377_right := by decide +kernel

private def box12112_18_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram377_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130))).map Grid.toRows)
private def box12112_18_gram378_run0 : Option (Grid 12) := box12112_18_gram378_run0Rows.map Grid.ofRows
private theorem box12112_18_gram378_run0_eq : (box12112_18_gram377_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130)) = box12112_18_gram378_run0 := by decide +kernel

private theorem box12112_18_gram378_run : box12112_18_gram377_left.bind (run row12112Orientation.signs 6 0x728386528152653251322130) = box12112_18_gram378_run0 :=
  box12112_18_gram378_run0_eq

private def box12112_18_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram378_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram378_left : Option (Grid 12) := box12112_18_gram378_leftRows.map Grid.ofRows
private theorem box12112_18_gram378_left_eq : splitChild? row12112Orientation.signs box12112_18_gram378_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram378_left := by decide +kernel

private def box12112_18_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram378_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram378_right : Option (Grid 12) := box12112_18_gram378_rightRows.map Grid.ofRows
private theorem box12112_18_gram378_right_eq : splitChild? row12112Orientation.signs box12112_18_gram378_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram378_right := by decide +kernel

private def box12112_18_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram378_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b165768386326532))).map Grid.toRows)
private def box12112_18_gram379_run0 : Option (Grid 12) := box12112_18_gram379_run0Rows.map Grid.ofRows
private theorem box12112_18_gram379_run0_eq : (box12112_18_gram378_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b165768386326532)) = box12112_18_gram379_run0 := by decide +kernel

private theorem box12112_18_gram379_run : box12112_18_gram378_left.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b165768386326532) = box12112_18_gram379_run0 :=
  box12112_18_gram379_run0_eq

private def box12112_18_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram379_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram379_left : Option (Grid 12) := box12112_18_gram379_leftRows.map Grid.ofRows
private theorem box12112_18_gram379_left_eq : splitChild? row12112Orientation.signs box12112_18_gram379_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram379_left := by decide +kernel

private def box12112_18_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram379_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram379_right : Option (Grid 12) := box12112_18_gram379_rightRows.map Grid.ofRows
private theorem box12112_18_gram379_right_eq : splitChild? row12112Orientation.signs box12112_18_gram379_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram379_right := by decide +kernel

private def box12112_18_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram379_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194b563b2639182b372b17271329286728365825382518286328132))).map Grid.toRows)
private def box12112_18_gram380_run0 : Option (Grid 12) := box12112_18_gram380_run0Rows.map Grid.ofRows
private theorem box12112_18_gram380_run0_eq : (box12112_18_gram379_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194b563b2639182b372b17271329286728365825382518286328132)) = box12112_18_gram380_run0 := by decide +kernel

private theorem box12112_18_gram380_run : box12112_18_gram379_left.bind (run row12112Orientation.signs 18 0xb172713272b1b1a5a194b563b2639182b372b17271329286728365825382518286328132) = box12112_18_gram380_run0 :=
  box12112_18_gram380_run0_eq

def box12112_18_gram380 : Tree 12 := .close 18 0xb172713272b1b1a5a194b563b2639182b372b17271329286728365825382518286328132
private theorem box12112_18_gram380_checked : box12112_18_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram380_run (by decide +kernel)

private def box12112_18_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram379_right.bind (run row12112Orientation.signs 32 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b38673b5636582a182b132a251b387a8b576b3b8738673b863b563b2636582b38776b3b873b863b387b873b863b372a1947283b263538291825182b37286328132))).map Grid.toRows)
private def box12112_18_gram381_run0 : Option (Grid 12) := box12112_18_gram381_run0Rows.map Grid.ofRows
private theorem box12112_18_gram381_run0_eq : (box12112_18_gram379_right.bind (run row12112Orientation.signs 32 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b38673b5636582a182b132a251b387a8b576b3b8738673b863b563b2636582b38776b3b873b863b387b873b863b372a1947283b263538291825182b37286328132)) = box12112_18_gram381_run0 := by decide +kernel

private def box12112_18_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram381_run0.bind (run row12112Orientation.signs 18 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b3))).map Grid.toRows)
private def box12112_18_gram381_run32 : Option (Grid 12) := box12112_18_gram381_run32Rows.map Grid.ofRows
private theorem box12112_18_gram381_run32_eq : (box12112_18_gram381_run0.bind (run row12112Orientation.signs 18 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b3)) = box12112_18_gram381_run32 := by decide +kernel

private theorem box12112_18_gram381_run : box12112_18_gram379_right.bind (run row12112Orientation.signs 50 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b38673b5636582a182b132a251b387a8b576b3b8738673b863b563b2636582b38776b3b873b863b387b873b863b372a1947283b263538291825182b37286328132) = box12112_18_gram381_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b38673b5636582a182b132a251b387a8b576b3b8738673b863b563b2636582b38776b3b873b863b387b873b863b372a1947283b263538291825182b37286328132 box12112_18_gram381_run0_eq (box12112_18_gram381_run32_eq)

def box12112_18_gram381 : Tree 12 := .close 50 0x21858175758371835183756365825382815286328132758182517521532151bab1a576b38673b5636582a182b132a251b387a8b576b3b8738673b863b563b2636582b38776b3b873b863b387b873b863b372a1947283b263538291825182b37286328132
private theorem box12112_18_gram381_checked : box12112_18_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram381_run (by decide +kernel)

def box12112_18_gram379 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b276b165768386326532 2 8 (-103808708221116) box12112_18_gram380 box12112_18_gram381
private theorem box12112_18_gram379_checked : box12112_18_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram379_run box12112_18_gram379_left_eq box12112_18_gram379_right_eq box12112_18_gram380_checked box12112_18_gram381_checked

private def box12112_18_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram378_right.bind (run row12112Orientation.signs 4 0xb376768376326132))).map Grid.toRows)
private def box12112_18_gram382_run0 : Option (Grid 12) := box12112_18_gram382_run0Rows.map Grid.ofRows
private theorem box12112_18_gram382_run0_eq : (box12112_18_gram378_right.bind (run row12112Orientation.signs 4 0xb376768376326132)) = box12112_18_gram382_run0 := by decide +kernel

private theorem box12112_18_gram382_run : box12112_18_gram378_right.bind (run row12112Orientation.signs 4 0xb376768376326132) = box12112_18_gram382_run0 :=
  box12112_18_gram382_run0_eq

private def box12112_18_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram382_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram382_left : Option (Grid 12) := box12112_18_gram382_leftRows.map Grid.ofRows
private theorem box12112_18_gram382_left_eq : splitChild? row12112Orientation.signs box12112_18_gram382_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram382_left := by decide +kernel

private def box12112_18_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram382_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram382_right : Option (Grid 12) := box12112_18_gram382_rightRows.map Grid.ofRows
private theorem box12112_18_gram382_right_eq : splitChild? row12112Orientation.signs box12112_18_gram382_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram382_right := by decide +kernel

private def box12112_18_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram382_left.bind (run row12112Orientation.signs 32 0xb1a5b263a182a251a8b5a285b873b563a182b372b832a251a8b5b873b563b263b372b832b263b372b263b372b263b372a1947283b263658253829182518286328132))).map Grid.toRows)
private def box12112_18_gram383_run0 : Option (Grid 12) := box12112_18_gram383_run0Rows.map Grid.ofRows
private theorem box12112_18_gram383_run0_eq : (box12112_18_gram382_left.bind (run row12112Orientation.signs 32 0xb1a5b263a182a251a8b5a285b873b563a182b372b832a251a8b5b873b563b263b372b832b263b372b263b372b263b372a1947283b263658253829182518286328132)) = box12112_18_gram383_run0 := by decide +kernel

private def box12112_18_gram383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram383_run0.bind (run row12112Orientation.signs 1 0xb1a5))).map Grid.toRows)
private def box12112_18_gram383_run32 : Option (Grid 12) := box12112_18_gram383_run32Rows.map Grid.ofRows
private theorem box12112_18_gram383_run32_eq : (box12112_18_gram383_run0.bind (run row12112Orientation.signs 1 0xb1a5)) = box12112_18_gram383_run32 := by decide +kernel

private theorem box12112_18_gram383_run : box12112_18_gram382_left.bind (run row12112Orientation.signs 33 0xb1a5b263a182a251a8b5a285b873b563a182b372b832a251a8b5b873b563b263b372b832b263b372b263b372b263b372a1947283b263658253829182518286328132) = box12112_18_gram383_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb1a5b263a182a251a8b5a285b873b563a182b372b832a251a8b5b873b563b263b372b832b263b372b263b372b263b372a1947283b263658253829182518286328132 box12112_18_gram383_run0_eq (box12112_18_gram383_run32_eq)

private def box12112_18_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram383_run32 0 0 2 3 (63696979072529) false).map Grid.toRows)
private def box12112_18_gram383_left : Option (Grid 12) := box12112_18_gram383_leftRows.map Grid.ofRows
private theorem box12112_18_gram383_left_eq : splitChild? row12112Orientation.signs box12112_18_gram383_run32 0 0 2 3 (63696979072529) false = box12112_18_gram383_left := by decide +kernel

private def box12112_18_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram383_run32 0 0 2 3 (63696979072529) true).map Grid.toRows)
private def box12112_18_gram383_right : Option (Grid 12) := box12112_18_gram383_rightRows.map Grid.ofRows
private theorem box12112_18_gram383_right_eq : splitChild? row12112Orientation.signs box12112_18_gram383_run32 0 0 2 3 (63696979072529) true = box12112_18_gram383_right := by decide +kernel

private def box12112_18_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram383_left.bind (run row12112Orientation.signs 9 0xb1a5b56353825182b3726532b13281325132))).map Grid.toRows)
private def box12112_18_gram384_run0 : Option (Grid 12) := box12112_18_gram384_run0Rows.map Grid.ofRows
private theorem box12112_18_gram384_run0_eq : (box12112_18_gram383_left.bind (run row12112Orientation.signs 9 0xb1a5b56353825182b3726532b13281325132)) = box12112_18_gram384_run0 := by decide +kernel

private theorem box12112_18_gram384_run : box12112_18_gram383_left.bind (run row12112Orientation.signs 9 0xb1a5b56353825182b3726532b13281325132) = box12112_18_gram384_run0 :=
  box12112_18_gram384_run0_eq

def box12112_18_gram384 : Tree 12 := .close 9 0xb1a5b56353825182b3726532b13281325132
private theorem box12112_18_gram384_checked : box12112_18_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram384_run (by decide +kernel)

private def box12112_18_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram383_right.bind (run row12112Orientation.signs 6 0xb1a5a1949182b13281322130))).map Grid.toRows)
private def box12112_18_gram385_run0 : Option (Grid 12) := box12112_18_gram385_run0Rows.map Grid.ofRows
private theorem box12112_18_gram385_run0_eq : (box12112_18_gram383_right.bind (run row12112Orientation.signs 6 0xb1a5a1949182b13281322130)) = box12112_18_gram385_run0 := by decide +kernel

private theorem box12112_18_gram385_run : box12112_18_gram383_right.bind (run row12112Orientation.signs 6 0xb1a5a1949182b13281322130) = box12112_18_gram385_run0 :=
  box12112_18_gram385_run0_eq

def box12112_18_gram385 : Tree 12 := .close 6 0xb1a5a1949182b13281322130
private theorem box12112_18_gram385_checked : box12112_18_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram385_run (by decide +kernel)

def box12112_18_gram383 : Tree 12 := .split 33 0xb1a5b263a182a251a8b5a285b873b563a182b372b832a251a8b5b873b563b263b372b832b263b372b263b372b263b372a1947283b263658253829182518286328132 2 3 (63696979072529) box12112_18_gram384 box12112_18_gram385
private theorem box12112_18_gram383_checked : box12112_18_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram383_run box12112_18_gram383_left_eq box12112_18_gram383_right_eq box12112_18_gram384_checked box12112_18_gram385_checked

private def box12112_18_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram382_right.bind (run row12112Orientation.signs 5 0x81948461918286328132))).map Grid.toRows)
private def box12112_18_gram386_run0 : Option (Grid 12) := box12112_18_gram386_run0Rows.map Grid.ofRows
private theorem box12112_18_gram386_run0_eq : (box12112_18_gram382_right.bind (run row12112Orientation.signs 5 0x81948461918286328132)) = box12112_18_gram386_run0 := by decide +kernel

private theorem box12112_18_gram386_run : box12112_18_gram382_right.bind (run row12112Orientation.signs 5 0x81948461918286328132) = box12112_18_gram386_run0 :=
  box12112_18_gram386_run0_eq

def box12112_18_gram386 : Tree 12 := .close 5 0x81948461918286328132
private theorem box12112_18_gram386_checked : box12112_18_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram382_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram386_run (by decide +kernel)

def box12112_18_gram382 : Tree 12 := .split 4 0xb376768376326132 2 8 (-103808708221116) box12112_18_gram383 box12112_18_gram386
private theorem box12112_18_gram382_checked : box12112_18_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram382_run box12112_18_gram382_left_eq box12112_18_gram382_right_eq box12112_18_gram383_checked box12112_18_gram386_checked

def box12112_18_gram378 : Tree 12 := .split 6 0x728386528152653251322130 3 6 (-18970789882913) box12112_18_gram379 box12112_18_gram382
private theorem box12112_18_gram378_checked : box12112_18_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram378_run box12112_18_gram378_left_eq box12112_18_gram378_right_eq box12112_18_gram379_checked box12112_18_gram382_checked

private def box12112_18_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram377_right.bind (run row12112Orientation.signs 4 0x9271728381322130))).map Grid.toRows)
private def box12112_18_gram387_run0 : Option (Grid 12) := box12112_18_gram387_run0Rows.map Grid.ofRows
private theorem box12112_18_gram387_run0_eq : (box12112_18_gram377_right.bind (run row12112Orientation.signs 4 0x9271728381322130)) = box12112_18_gram387_run0 := by decide +kernel

private theorem box12112_18_gram387_run : box12112_18_gram377_right.bind (run row12112Orientation.signs 4 0x9271728381322130) = box12112_18_gram387_run0 :=
  box12112_18_gram387_run0_eq

private def box12112_18_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram387_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram387_left : Option (Grid 12) := box12112_18_gram387_leftRows.map Grid.ofRows
private theorem box12112_18_gram387_left_eq : splitChild? row12112Orientation.signs box12112_18_gram387_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram387_left := by decide +kernel

private def box12112_18_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram387_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram387_right : Option (Grid 12) := box12112_18_gram387_rightRows.map Grid.ofRows
private theorem box12112_18_gram387_right_eq : splitChild? row12112Orientation.signs box12112_18_gram387_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram387_right := by decide +kernel

private def box12112_18_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram387_left.bind (run row12112Orientation.signs 5 0x72639362863261326032))).map Grid.toRows)
private def box12112_18_gram388_run0 : Option (Grid 12) := box12112_18_gram388_run0Rows.map Grid.ofRows
private theorem box12112_18_gram388_run0_eq : (box12112_18_gram387_left.bind (run row12112Orientation.signs 5 0x72639362863261326032)) = box12112_18_gram388_run0 := by decide +kernel

private theorem box12112_18_gram388_run : box12112_18_gram387_left.bind (run row12112Orientation.signs 5 0x72639362863261326032) = box12112_18_gram388_run0 :=
  box12112_18_gram388_run0_eq

private def box12112_18_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram388_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram388_left : Option (Grid 12) := box12112_18_gram388_leftRows.map Grid.ofRows
private theorem box12112_18_gram388_left_eq : splitChild? row12112Orientation.signs box12112_18_gram388_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram388_left := by decide +kernel

private def box12112_18_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram388_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram388_right : Option (Grid 12) := box12112_18_gram388_rightRows.map Grid.ofRows
private theorem box12112_18_gram388_right_eq : splitChild? row12112Orientation.signs box12112_18_gram388_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram388_right := by decide +kernel

private def box12112_18_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram388_left.bind (run row12112Orientation.signs 7 0x8296863282969271728391838632))).map Grid.toRows)
private def box12112_18_gram389_run0 : Option (Grid 12) := box12112_18_gram389_run0Rows.map Grid.ofRows
private theorem box12112_18_gram389_run0_eq : (box12112_18_gram388_left.bind (run row12112Orientation.signs 7 0x8296863282969271728391838632)) = box12112_18_gram389_run0 := by decide +kernel

private theorem box12112_18_gram389_run : box12112_18_gram388_left.bind (run row12112Orientation.signs 7 0x8296863282969271728391838632) = box12112_18_gram389_run0 :=
  box12112_18_gram389_run0_eq

def box12112_18_gram389 : Tree 12 := .close 7 0x8296863282969271728391838632
private theorem box12112_18_gram389_checked : box12112_18_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram389_run (by decide +kernel)

private def box12112_18_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram388_right.bind (run row12112Orientation.signs 32 0x8421849042968196928691869086619464838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032))).map Grid.toRows)
private def box12112_18_gram390_run0 : Option (Grid 12) := box12112_18_gram390_run0Rows.map Grid.ofRows
private theorem box12112_18_gram390_run0_eq : (box12112_18_gram388_right.bind (run row12112Orientation.signs 32 0x8421849042968196928691869086619464838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032)) = box12112_18_gram390_run0 := by decide +kernel

private def box12112_18_gram390_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram390_run0.bind (run row12112Orientation.signs 8 0x84218490429681969286918690866194))).map Grid.toRows)
private def box12112_18_gram390_run32 : Option (Grid 12) := box12112_18_gram390_run32Rows.map Grid.ofRows
private theorem box12112_18_gram390_run32_eq : (box12112_18_gram390_run0.bind (run row12112Orientation.signs 8 0x84218490429681969286918690866194)) = box12112_18_gram390_run32 := by decide +kernel

private theorem box12112_18_gram390_run : box12112_18_gram388_right.bind (run row12112Orientation.signs 40 0x8421849042968196928691869086619464838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032) = box12112_18_gram390_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x8421849042968196928691869086619464838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032 box12112_18_gram390_run0_eq (box12112_18_gram390_run32_eq)

def box12112_18_gram390 : Tree 12 := .close 40 0x8421849042968196928691869086619464838491439142518690549690868692918290829562905292719071903192869582918286329286867376326532813271325132703281307283538250828032
private theorem box12112_18_gram390_checked : box12112_18_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram390_run (by decide +kernel)

def box12112_18_gram388 : Tree 12 := .split 5 0x72639362863261326032 2 8 (-103808708221116) box12112_18_gram389 box12112_18_gram390
private theorem box12112_18_gram388_checked : box12112_18_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram388_run box12112_18_gram388_left_eq box12112_18_gram388_right_eq box12112_18_gram389_checked box12112_18_gram390_checked

private def box12112_18_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram387_right.bind (run row12112Orientation.signs 11 0x90717063902176839183726390639362865265326032))).map Grid.toRows)
private def box12112_18_gram391_run0 : Option (Grid 12) := box12112_18_gram391_run0Rows.map Grid.ofRows
private theorem box12112_18_gram391_run0_eq : (box12112_18_gram387_right.bind (run row12112Orientation.signs 11 0x90717063902176839183726390639362865265326032)) = box12112_18_gram391_run0 := by decide +kernel

private theorem box12112_18_gram391_run : box12112_18_gram387_right.bind (run row12112Orientation.signs 11 0x90717063902176839183726390639362865265326032) = box12112_18_gram391_run0 :=
  box12112_18_gram391_run0_eq

private def box12112_18_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram391_run0 0 0 2 8 (-103808708221116) false).map Grid.toRows)
private def box12112_18_gram391_left : Option (Grid 12) := box12112_18_gram391_leftRows.map Grid.ofRows
private theorem box12112_18_gram391_left_eq : splitChild? row12112Orientation.signs box12112_18_gram391_run0 0 0 2 8 (-103808708221116) false = box12112_18_gram391_left := by decide +kernel

private def box12112_18_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram391_run0 0 0 2 8 (-103808708221116) true).map Grid.toRows)
private def box12112_18_gram391_right : Option (Grid 12) := box12112_18_gram391_rightRows.map Grid.ofRows
private theorem box12112_18_gram391_right_eq : splitChild? row12112Orientation.signs box12112_18_gram391_run0 0 0 2 8 (-103808708221116) true = box12112_18_gram391_right := by decide +kernel

private def box12112_18_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram391_left.bind (run row12112Orientation.signs 3 0x768372838632))).map Grid.toRows)
private def box12112_18_gram392_run0 : Option (Grid 12) := box12112_18_gram392_run0Rows.map Grid.ofRows
private theorem box12112_18_gram392_run0_eq : (box12112_18_gram391_left.bind (run row12112Orientation.signs 3 0x768372838632)) = box12112_18_gram392_run0 := by decide +kernel

private theorem box12112_18_gram392_run : box12112_18_gram391_left.bind (run row12112Orientation.signs 3 0x768372838632) = box12112_18_gram392_run0 :=
  box12112_18_gram392_run0_eq

private def box12112_18_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram392_run0 0 0 2 3 (79848807956775) false).map Grid.toRows)
private def box12112_18_gram392_left : Option (Grid 12) := box12112_18_gram392_leftRows.map Grid.ofRows
private theorem box12112_18_gram392_left_eq : splitChild? row12112Orientation.signs box12112_18_gram392_run0 0 0 2 3 (79848807956775) false = box12112_18_gram392_left := by decide +kernel

private def box12112_18_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram392_run0 0 0 2 3 (79848807956775) true).map Grid.toRows)
private def box12112_18_gram392_right : Option (Grid 12) := box12112_18_gram392_rightRows.map Grid.ofRows
private theorem box12112_18_gram392_right_eq : splitChild? row12112Orientation.signs box12112_18_gram392_run0 0 0 2 3 (79848807956775) true = box12112_18_gram392_right := by decide +kernel

private def box12112_18_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram392_left.bind (run row12112Orientation.signs 23 0x80548461546165218690619891838063518286328132907171837063906286528152653281326132513260322130))).map Grid.toRows)
private def box12112_18_gram393_run0 : Option (Grid 12) := box12112_18_gram393_run0Rows.map Grid.ofRows
private theorem box12112_18_gram393_run0_eq : (box12112_18_gram392_left.bind (run row12112Orientation.signs 23 0x80548461546165218690619891838063518286328132907171837063906286528152653281326132513260322130)) = box12112_18_gram393_run0 := by decide +kernel

private theorem box12112_18_gram393_run : box12112_18_gram392_left.bind (run row12112Orientation.signs 23 0x80548461546165218690619891838063518286328132907171837063906286528152653281326132513260322130) = box12112_18_gram393_run0 :=
  box12112_18_gram393_run0_eq

def box12112_18_gram393 : Tree 12 := .close 23 0x80548461546165218690619891838063518286328132907171837063906286528152653281326132513260322130
private theorem box12112_18_gram393_checked : box12112_18_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram392_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram393_run (by decide +kernel)

private def box12112_18_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram392_right.bind (run row12112Orientation.signs 4 0x8296928686329271))).map Grid.toRows)
private def box12112_18_gram394_run0 : Option (Grid 12) := box12112_18_gram394_run0Rows.map Grid.ofRows
private theorem box12112_18_gram394_run0_eq : (box12112_18_gram392_right.bind (run row12112Orientation.signs 4 0x8296928686329271)) = box12112_18_gram394_run0 := by decide +kernel

private theorem box12112_18_gram394_run : box12112_18_gram392_right.bind (run row12112Orientation.signs 4 0x8296928686329271) = box12112_18_gram394_run0 :=
  box12112_18_gram394_run0_eq

def box12112_18_gram394 : Tree 12 := .close 4 0x8296928686329271
private theorem box12112_18_gram394_checked : box12112_18_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram392_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram394_run (by decide +kernel)

def box12112_18_gram392 : Tree 12 := .split 3 0x768372838632 2 3 (79848807956775) box12112_18_gram393 box12112_18_gram394
private theorem box12112_18_gram392_checked : box12112_18_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram391_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram392_run box12112_18_gram392_left_eq box12112_18_gram392_right_eq box12112_18_gram393_checked box12112_18_gram394_checked

private def box12112_18_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram391_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3729286b276b16576836582863251328690728386528032))).map Grid.toRows)
private def box12112_18_gram395_run0 : Option (Grid 12) := box12112_18_gram395_run0Rows.map Grid.ofRows
private theorem box12112_18_gram395_run0_eq : (box12112_18_gram391_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3729286b276b16576836582863251328690728386528032)) = box12112_18_gram395_run0 := by decide +kernel

private theorem box12112_18_gram395_run : box12112_18_gram391_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b3729286b276b16576836582863251328690728386528032) = box12112_18_gram395_run0 :=
  box12112_18_gram395_run0_eq

private def box12112_18_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram395_run0 0 0 2 3 (79848807956775) false).map Grid.toRows)
private def box12112_18_gram395_left : Option (Grid 12) := box12112_18_gram395_leftRows.map Grid.ofRows
private theorem box12112_18_gram395_left_eq : splitChild? row12112Orientation.signs box12112_18_gram395_run0 0 0 2 3 (79848807956775) false = box12112_18_gram395_left := by decide +kernel

private def box12112_18_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram395_run0 0 0 2 3 (79848807956775) true).map Grid.toRows)
private def box12112_18_gram395_right : Option (Grid 12) := box12112_18_gram395_rightRows.map Grid.ofRows
private theorem box12112_18_gram395_right_eq : splitChild? row12112Orientation.signs box12112_18_gram395_run0 0 0 2 3 (79848807956775) true = box12112_18_gram395_right := by decide +kernel

private def box12112_18_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram395_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b563b263658291825182b37286328132))).map Grid.toRows)
private def box12112_18_gram396_run0 : Option (Grid 12) := box12112_18_gram396_run0Rows.map Grid.ofRows
private theorem box12112_18_gram396_run0_eq : (box12112_18_gram395_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b563b263658291825182b37286328132)) = box12112_18_gram396_run0 := by decide +kernel

private theorem box12112_18_gram396_run : box12112_18_gram395_left.bind (run row12112Orientation.signs 12 0x21b7b1a5a1947183b563b263658291825182b37286328132) = box12112_18_gram396_run0 :=
  box12112_18_gram396_run0_eq

def box12112_18_gram396 : Tree 12 := .close 12 0x21b7b1a5a1947183b563b263658291825182b37286328132
private theorem box12112_18_gram396_checked : box12112_18_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram396_run (by decide +kernel)

private def box12112_18_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram395_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194728391837183b563b26353825182b37293626532813251322130))).map Grid.toRows)
private def box12112_18_gram397_run0 : Option (Grid 12) := box12112_18_gram397_run0Rows.map Grid.ofRows
private theorem box12112_18_gram397_run0_eq : (box12112_18_gram395_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194728391837183b563b26353825182b37293626532813251322130)) = box12112_18_gram397_run0 := by decide +kernel

private theorem box12112_18_gram397_run : box12112_18_gram395_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a194728391837183b563b26353825182b37293626532813251322130) = box12112_18_gram397_run0 :=
  box12112_18_gram397_run0_eq

def box12112_18_gram397 : Tree 12 := .close 16 0x21b7b1a5a194728391837183b563b26353825182b37293626532813251322130
private theorem box12112_18_gram397_checked : box12112_18_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram397_run (by decide +kernel)

def box12112_18_gram395 : Tree 12 := .split 17 0xb263b372b263b372b263b3729286b276b16576836582863251328690728386528032 2 3 (79848807956775) box12112_18_gram396 box12112_18_gram397
private theorem box12112_18_gram395_checked : box12112_18_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram391_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram395_run box12112_18_gram395_left_eq box12112_18_gram395_right_eq box12112_18_gram396_checked box12112_18_gram397_checked

def box12112_18_gram391 : Tree 12 := .split 11 0x90717063902176839183726390639362865265326032 2 8 (-103808708221116) box12112_18_gram392 box12112_18_gram395
private theorem box12112_18_gram391_checked : box12112_18_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram391_run box12112_18_gram391_left_eq box12112_18_gram391_right_eq box12112_18_gram392_checked box12112_18_gram395_checked

def box12112_18_gram387 : Tree 12 := .split 4 0x9271728381322130 3 6 (-18970789882913) box12112_18_gram388 box12112_18_gram391
private theorem box12112_18_gram387_checked : box12112_18_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram387_run box12112_18_gram387_left_eq box12112_18_gram387_right_eq box12112_18_gram388_checked box12112_18_gram391_checked

def box12112_18_gram377 : Tree 12 := .split 1 0x5120 2 3 (71772893514652) box12112_18_gram378 box12112_18_gram387
private theorem box12112_18_gram377_checked : box12112_18_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram376_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram377_run box12112_18_gram377_left_eq box12112_18_gram377_right_eq box12112_18_gram378_checked box12112_18_gram387_checked

private def box12112_18_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram376_right.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_18_gram398_run0 : Option (Grid 12) := box12112_18_gram398_run0Rows.map Grid.ofRows
private theorem box12112_18_gram398_run0_eq : (box12112_18_gram376_right.bind (run row12112Orientation.signs 1 0x5120)) = box12112_18_gram398_run0 := by decide +kernel

private theorem box12112_18_gram398_run : box12112_18_gram376_right.bind (run row12112Orientation.signs 1 0x5120) = box12112_18_gram398_run0 :=
  box12112_18_gram398_run0_eq

private def box12112_18_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram398_run0 0 0 2 3 (71772893514652) false).map Grid.toRows)
private def box12112_18_gram398_left : Option (Grid 12) := box12112_18_gram398_leftRows.map Grid.ofRows
private theorem box12112_18_gram398_left_eq : splitChild? row12112Orientation.signs box12112_18_gram398_run0 0 0 2 3 (71772893514652) false = box12112_18_gram398_left := by decide +kernel

private def box12112_18_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram398_run0 0 0 2 3 (71772893514652) true).map Grid.toRows)
private def box12112_18_gram398_right : Option (Grid 12) := box12112_18_gram398_rightRows.map Grid.ofRows
private theorem box12112_18_gram398_right_eq : splitChild? row12112Orientation.signs box12112_18_gram398_run0 0 0 2 3 (71772893514652) true = box12112_18_gram398_right := by decide +kernel

private def box12112_18_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram398_left.bind (run row12112Orientation.signs 32 0xb1a5a19491825182b1328132928686b382b3b873b387b873b563b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130))).map Grid.toRows)
private def box12112_18_gram399_run0 : Option (Grid 12) := box12112_18_gram399_run0Rows.map Grid.ofRows
private theorem box12112_18_gram399_run0_eq : (box12112_18_gram398_left.bind (run row12112Orientation.signs 32 0xb1a5a19491825182b1328132928686b382b3b873b387b873b563b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130)) = box12112_18_gram399_run0 := by decide +kernel

private def box12112_18_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram399_run0.bind (run row12112Orientation.signs 5 0xb1a5a19491825182b132))).map Grid.toRows)
private def box12112_18_gram399_run32 : Option (Grid 12) := box12112_18_gram399_run32Rows.map Grid.ofRows
private theorem box12112_18_gram399_run32_eq : (box12112_18_gram399_run0.bind (run row12112Orientation.signs 5 0xb1a5a19491825182b132)) = box12112_18_gram399_run32 := by decide +kernel

private theorem box12112_18_gram399_run : box12112_18_gram398_left.bind (run row12112Orientation.signs 37 0xb1a5a19491825182b1328132928686b382b3b873b387b873b563b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130) = box12112_18_gram399_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a19491825182b1328132928686b382b3b873b387b873b563b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130 box12112_18_gram399_run0_eq (box12112_18_gram399_run32_eq)

def box12112_18_gram399 : Tree 12 := .close 37 0xb1a5a19491825182b1328132928686b382b3b873b387b873b563b263b8326532b3875386b873b863b263b387b873b863b387b873b863b372b276b1657683863272838652653251322130
private theorem box12112_18_gram399_checked : box12112_18_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram399_run (by decide +kernel)

private def box12112_18_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram398_right.bind (run row12112Orientation.signs 7 0x867376324210b165728351322130))).map Grid.toRows)
private def box12112_18_gram400_run0 : Option (Grid 12) := box12112_18_gram400_run0Rows.map Grid.ofRows
private theorem box12112_18_gram400_run0_eq : (box12112_18_gram398_right.bind (run row12112Orientation.signs 7 0x867376324210b165728351322130)) = box12112_18_gram400_run0 := by decide +kernel

private theorem box12112_18_gram400_run : box12112_18_gram398_right.bind (run row12112Orientation.signs 7 0x867376324210b165728351322130) = box12112_18_gram400_run0 :=
  box12112_18_gram400_run0_eq

private def box12112_18_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram400_run0 0 0 3 6 (-18970789882913) false).map Grid.toRows)
private def box12112_18_gram400_left : Option (Grid 12) := box12112_18_gram400_leftRows.map Grid.ofRows
private theorem box12112_18_gram400_left_eq : splitChild? row12112Orientation.signs box12112_18_gram400_run0 0 0 3 6 (-18970789882913) false = box12112_18_gram400_left := by decide +kernel

private def box12112_18_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram400_run0 0 0 3 6 (-18970789882913) true).map Grid.toRows)
private def box12112_18_gram400_right : Option (Grid 12) := box12112_18_gram400_rightRows.map Grid.ofRows
private theorem box12112_18_gram400_right_eq : splitChild? row12112Orientation.signs box12112_18_gram400_run0 0 0 3 6 (-18970789882913) true = box12112_18_gram400_right := by decide +kernel

private def box12112_18_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram400_left.bind (run row12112Orientation.signs 4 0xb376768361326032))).map Grid.toRows)
private def box12112_18_gram401_run0 : Option (Grid 12) := box12112_18_gram401_run0Rows.map Grid.ofRows
private theorem box12112_18_gram401_run0_eq : (box12112_18_gram400_left.bind (run row12112Orientation.signs 4 0xb376768361326032)) = box12112_18_gram401_run0 := by decide +kernel

private theorem box12112_18_gram401_run : box12112_18_gram400_left.bind (run row12112Orientation.signs 4 0xb376768361326032) = box12112_18_gram401_run0 :=
  box12112_18_gram401_run0_eq

private def box12112_18_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram401_run0 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram401_left : Option (Grid 12) := box12112_18_gram401_leftRows.map Grid.ofRows
private theorem box12112_18_gram401_left_eq : splitChild? row12112Orientation.signs box12112_18_gram401_run0 0 0 2 8 (-80811193547058) false = box12112_18_gram401_left := by decide +kernel

private def box12112_18_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram401_run0 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram401_right : Option (Grid 12) := box12112_18_gram401_rightRows.map Grid.ofRows
private theorem box12112_18_gram401_right_eq : splitChild? row12112Orientation.signs box12112_18_gram401_run0 0 0 2 8 (-80811193547058) true = box12112_18_gram401_right := by decide +kernel

private def box12112_18_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram401_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37292867283b26365828632))).map Grid.toRows)
private def box12112_18_gram402_run0 : Option (Grid 12) := box12112_18_gram402_run0Rows.map Grid.ofRows
private theorem box12112_18_gram402_run0_eq : (box12112_18_gram401_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37292867283b26365828632)) = box12112_18_gram402_run0 := by decide +kernel

private theorem box12112_18_gram402_run : box12112_18_gram401_left.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b263b37292867283b26365828632) = box12112_18_gram402_run0 :=
  box12112_18_gram402_run0_eq

private def box12112_18_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram402_run0 0 0 2 3 (79848807956775) false).map Grid.toRows)
private def box12112_18_gram402_left : Option (Grid 12) := box12112_18_gram402_leftRows.map Grid.ofRows
private theorem box12112_18_gram402_left_eq : splitChild? row12112Orientation.signs box12112_18_gram402_run0 0 0 2 3 (79848807956775) false = box12112_18_gram402_left := by decide +kernel

private def box12112_18_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram402_run0 0 0 2 3 (79848807956775) true).map Grid.toRows)
private def box12112_18_gram402_right : Option (Grid 12) := box12112_18_gram402_rightRows.map Grid.ofRows
private theorem box12112_18_gram402_right_eq : splitChild? row12112Orientation.signs box12112_18_gram402_run0 0 0 2 3 (79848807956775) true = box12112_18_gram402_right := by decide +kernel

private def box12112_18_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram402_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132))).map Grid.toRows)
private def box12112_18_gram403_run0 : Option (Grid 12) := box12112_18_gram403_run0Rows.map Grid.ofRows
private theorem box12112_18_gram403_run0_eq : (box12112_18_gram402_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132)) = box12112_18_gram403_run0 := by decide +kernel

private theorem box12112_18_gram403_run : box12112_18_gram402_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132) = box12112_18_gram403_run0 :=
  box12112_18_gram403_run0_eq

def box12112_18_gram403 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132
private theorem box12112_18_gram403_checked : box12112_18_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram403_run (by decide +kernel)

private def box12112_18_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram402_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947183b563538291825182b3726532813251322130))).map Grid.toRows)
private def box12112_18_gram404_run0 : Option (Grid 12) := box12112_18_gram404_run0Rows.map Grid.ofRows
private theorem box12112_18_gram404_run0_eq : (box12112_18_gram402_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947183b563538291825182b3726532813251322130)) = box12112_18_gram404_run0 := by decide +kernel

private theorem box12112_18_gram404_run : box12112_18_gram402_right.bind (run row12112Orientation.signs 13 0x21b7b1a5a1947183b563538291825182b3726532813251322130) = box12112_18_gram404_run0 :=
  box12112_18_gram404_run0_eq

def box12112_18_gram404 : Tree 12 := .close 13 0x21b7b1a5a1947183b563538291825182b3726532813251322130
private theorem box12112_18_gram404_checked : box12112_18_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram404_run (by decide +kernel)

def box12112_18_gram402 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b263b37292867283b26365828632 2 3 (79848807956775) box12112_18_gram403 box12112_18_gram404
private theorem box12112_18_gram402_checked : box12112_18_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram401_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram402_run box12112_18_gram402_left_eq box12112_18_gram402_right_eq box12112_18_gram403_checked box12112_18_gram404_checked

private def box12112_18_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram401_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132))).map Grid.toRows)
private def box12112_18_gram405_run0 : Option (Grid 12) := box12112_18_gram405_run0Rows.map Grid.ofRows
private theorem box12112_18_gram405_run0_eq : (box12112_18_gram401_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132)) = box12112_18_gram405_run0 := by decide +kernel

private theorem box12112_18_gram405_run : box12112_18_gram401_right.bind (run row12112Orientation.signs 9 0x619491849182842164804285806386328132) = box12112_18_gram405_run0 :=
  box12112_18_gram405_run0_eq

def box12112_18_gram405 : Tree 12 := .close 9 0x619491849182842164804285806386328132
private theorem box12112_18_gram405_checked : box12112_18_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram401_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram405_run (by decide +kernel)

def box12112_18_gram401 : Tree 12 := .split 4 0xb376768361326032 2 8 (-80811193547058) box12112_18_gram402 box12112_18_gram405
private theorem box12112_18_gram401_checked : box12112_18_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram400_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram401_run box12112_18_gram401_left_eq box12112_18_gram401_right_eq box12112_18_gram402_checked box12112_18_gram405_checked

private def box12112_18_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram400_right.bind (run row12112Orientation.signs 32 0xb387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2635082b372b2767683b26380638632653261326032))).map Grid.toRows)
private def box12112_18_gram406_run0 : Option (Grid 12) := box12112_18_gram406_run0Rows.map Grid.ofRows
private theorem box12112_18_gram406_run0_eq : (box12112_18_gram400_right.bind (run row12112Orientation.signs 32 0xb387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2635082b372b2767683b26380638632653261326032)) = box12112_18_gram406_run0 := by decide +kernel

private def box12112_18_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram406_run0.bind (run row12112Orientation.signs 5 0xb387928676b3b8738673))).map Grid.toRows)
private def box12112_18_gram406_run32 : Option (Grid 12) := box12112_18_gram406_run32Rows.map Grid.ofRows
private theorem box12112_18_gram406_run32_eq : (box12112_18_gram406_run0.bind (run row12112Orientation.signs 5 0xb387928676b3b8738673)) = box12112_18_gram406_run32 := by decide +kernel

private theorem box12112_18_gram406_run : box12112_18_gram400_right.bind (run row12112Orientation.signs 37 0xb387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2635082b372b2767683b26380638632653261326032) = box12112_18_gram406_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2635082b372b2767683b26380638632653261326032 box12112_18_gram406_run0_eq (box12112_18_gram406_run32_eq)

private def box12112_18_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram406_run32 0 0 2 8 (-80811193547058) false).map Grid.toRows)
private def box12112_18_gram406_left : Option (Grid 12) := box12112_18_gram406_leftRows.map Grid.ofRows
private theorem box12112_18_gram406_left_eq : splitChild? row12112Orientation.signs box12112_18_gram406_run32 0 0 2 8 (-80811193547058) false = box12112_18_gram406_left := by decide +kernel

private def box12112_18_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_18_gram406_run32 0 0 2 8 (-80811193547058) true).map Grid.toRows)
private def box12112_18_gram406_right : Option (Grid 12) := box12112_18_gram406_rightRows.map Grid.ofRows
private theorem box12112_18_gram406_right_eq : splitChild? row12112Orientation.signs box12112_18_gram406_run32 0 0 2 8 (-80811193547058) true = box12112_18_gram406_right := by decide +kernel

private def box12112_18_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram406_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a6536582a182a251a821a321a3b7a8b5a7b5a285a194b873b5637563a1829182a352a2517521a150a0b8b3879286a8b5a194b8738673b863b563b06365825382918251825082a05281327132))).map Grid.toRows)
private def box12112_18_gram407_run0 : Option (Grid 12) := box12112_18_gram407_run0Rows.map Grid.ofRows
private theorem box12112_18_gram407_run0_eq : (box12112_18_gram406_left.bind (run row12112Orientation.signs 32 0x61a4a6b3a6536582a182a251a821a321a3b7a8b5a7b5a285a194b873b5637563a1829182a352a2517521a150a0b8b3879286a8b5a194b8738673b863b563b06365825382918251825082a05281327132)) = box12112_18_gram407_run0 := by decide +kernel

private def box12112_18_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram407_run0.bind (run row12112Orientation.signs 8 0x61a4a6b3a6536582a182a251a821a321))).map Grid.toRows)
private def box12112_18_gram407_run32 : Option (Grid 12) := box12112_18_gram407_run32Rows.map Grid.ofRows
private theorem box12112_18_gram407_run32_eq : (box12112_18_gram407_run0.bind (run row12112Orientation.signs 8 0x61a4a6b3a6536582a182a251a821a321)) = box12112_18_gram407_run32 := by decide +kernel

private theorem box12112_18_gram407_run : box12112_18_gram406_left.bind (run row12112Orientation.signs 40 0x61a4a6b3a6536582a182a251a821a321a3b7a8b5a7b5a285a194b873b5637563a1829182a352a2517521a150a0b8b3879286a8b5a194b8738673b863b563b06365825382918251825082a05281327132) = box12112_18_gram407_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x61a4a6b3a6536582a182a251a821a321a3b7a8b5a7b5a285a194b873b5637563a1829182a352a2517521a150a0b8b3879286a8b5a194b8738673b863b563b06365825382918251825082a05281327132 box12112_18_gram407_run0_eq (box12112_18_gram407_run32_eq)

def box12112_18_gram407 : Tree 12 := .close 40 0x61a4a6b3a6536582a182a251a821a321a3b7a8b5a7b5a285a194b873b5637563a1829182a352a2517521a150a0b8b3879286a8b5a194b8738673b863b563b06365825382918251825082a05281327132
private theorem box12112_18_gram407_checked : box12112_18_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_18_gram407_run (by decide +kernel)

private def box12112_18_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_18_gram406_right.bind (run row12112Orientation.signs 9 0x619491848421648042858063918286328132))).map Grid.toRows)
private def box12112_18_gram408_run0 : Option (Grid 12) := box12112_18_gram408_run0Rows.map Grid.ofRows
private theorem box12112_18_gram408_run0_eq : (box12112_18_gram406_right.bind (run row12112Orientation.signs 9 0x619491848421648042858063918286328132)) = box12112_18_gram408_run0 := by decide +kernel

private theorem box12112_18_gram408_run : box12112_18_gram406_right.bind (run row12112Orientation.signs 9 0x619491848421648042858063918286328132) = box12112_18_gram408_run0 :=
  box12112_18_gram408_run0_eq

def box12112_18_gram408 : Tree 12 := .close 9 0x619491848421648042858063918286328132
private theorem box12112_18_gram408_checked : box12112_18_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_18_gram408_run (by decide +kernel)

def box12112_18_gram406 : Tree 12 := .split 37 0xb387928676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2635082b372b2767683b26380638632653261326032 2 8 (-80811193547058) box12112_18_gram407 box12112_18_gram408
private theorem box12112_18_gram406_checked : box12112_18_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram400_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram406_run box12112_18_gram406_left_eq box12112_18_gram406_right_eq box12112_18_gram407_checked box12112_18_gram408_checked

def box12112_18_gram400 : Tree 12 := .split 7 0x867376324210b165728351322130 3 6 (-18970789882913) box12112_18_gram401 box12112_18_gram406
private theorem box12112_18_gram400_checked : box12112_18_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram400_run box12112_18_gram400_left_eq box12112_18_gram400_right_eq box12112_18_gram401_checked box12112_18_gram406_checked

def box12112_18_gram398 : Tree 12 := .split 1 0x5120 2 3 (71772893514652) box12112_18_gram399 box12112_18_gram400
private theorem box12112_18_gram398_checked : box12112_18_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram376_right = true :=
  Tree.checkToFrom_split_eq box12112_18_gram398_run box12112_18_gram398_left_eq box12112_18_gram398_right_eq box12112_18_gram399_checked box12112_18_gram400_checked

def box12112_18_gram376 : Tree 12 := .split 3 0x726350636532 2 8 (-92309950884087) box12112_18_gram377 box12112_18_gram398
theorem box12112_18_gram376_checked : box12112_18_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_18_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_18_gram376_run box12112_18_gram376_left_eq box12112_18_gram376_right_eq box12112_18_gram377_checked box12112_18_gram398_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
