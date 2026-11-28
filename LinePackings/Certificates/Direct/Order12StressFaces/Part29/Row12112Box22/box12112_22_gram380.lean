module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_22_gram380_run : box12112_22_gram346_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram346_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram346_right

private def box12112_22_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram346_right 0 0 3 6 (-52682235074837) false).map Grid.toRows)
private def box12112_22_gram380_left : Option (Grid 12) := box12112_22_gram380_leftRows.map Grid.ofRows
private theorem box12112_22_gram380_left_eq : splitChild? row12112Orientation.signs box12112_22_gram346_right 0 0 3 6 (-52682235074837) false = box12112_22_gram380_left := by decide +kernel

private def box12112_22_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram346_right 0 0 3 6 (-52682235074837) true).map Grid.toRows)
private def box12112_22_gram380_right : Option (Grid 12) := box12112_22_gram380_rightRows.map Grid.ofRows
private theorem box12112_22_gram380_right_eq : splitChild? row12112Orientation.signs box12112_22_gram346_right 0 0 3 6 (-52682235074837) true = box12112_22_gram380_right := by decide +kernel

private def box12112_22_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram380_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_22_gram381_run0 : Option (Grid 12) := box12112_22_gram381_run0Rows.map Grid.ofRows
private theorem box12112_22_gram381_run0_eq : (box12112_22_gram380_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_22_gram381_run0 := by decide +kernel

private theorem box12112_22_gram381_run : box12112_22_gram380_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_22_gram381_run0 :=
  box12112_22_gram381_run0_eq

private def box12112_22_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram381_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram381_left : Option (Grid 12) := box12112_22_gram381_leftRows.map Grid.ofRows
private theorem box12112_22_gram381_left_eq : splitChild? row12112Orientation.signs box12112_22_gram381_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram381_left := by decide +kernel

private def box12112_22_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram381_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram381_right : Option (Grid 12) := box12112_22_gram381_rightRows.map Grid.ofRows
private theorem box12112_22_gram381_right_eq : splitChild? row12112Orientation.signs box12112_22_gram381_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram381_right := by decide +kernel

private def box12112_22_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram381_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_22_gram382_run0 : Option (Grid 12) := box12112_22_gram382_run0Rows.map Grid.ofRows
private theorem box12112_22_gram382_run0_eq : (box12112_22_gram381_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_22_gram382_run0 := by decide +kernel

private theorem box12112_22_gram382_run : box12112_22_gram381_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_22_gram382_run0 :=
  box12112_22_gram382_run0_eq

private def box12112_22_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram382_run0 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram382_left : Option (Grid 12) := box12112_22_gram382_leftRows.map Grid.ofRows
private theorem box12112_22_gram382_left_eq : splitChild? row12112Orientation.signs box12112_22_gram382_run0 0 0 2 3 (73543157803229) false = box12112_22_gram382_left := by decide +kernel

private def box12112_22_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram382_run0 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram382_right : Option (Grid 12) := box12112_22_gram382_rightRows.map Grid.ofRows
private theorem box12112_22_gram382_right_eq : splitChild? row12112Orientation.signs box12112_22_gram382_run0 0 0 2 3 (73543157803229) true = box12112_22_gram382_right := by decide +kernel

private def box12112_22_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram382_left.bind (run row12112Orientation.signs 8 0x92719182813292718173713272832130))).map Grid.toRows)
private def box12112_22_gram383_run0 : Option (Grid 12) := box12112_22_gram383_run0Rows.map Grid.ofRows
private theorem box12112_22_gram383_run0_eq : (box12112_22_gram382_left.bind (run row12112Orientation.signs 8 0x92719182813292718173713272832130)) = box12112_22_gram383_run0 := by decide +kernel

private theorem box12112_22_gram383_run : box12112_22_gram382_left.bind (run row12112Orientation.signs 8 0x92719182813292718173713272832130) = box12112_22_gram383_run0 :=
  box12112_22_gram383_run0_eq

private def box12112_22_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram383_run0 0 0 3 6 (-64533081944977) false).map Grid.toRows)
private def box12112_22_gram383_left : Option (Grid 12) := box12112_22_gram383_leftRows.map Grid.ofRows
private theorem box12112_22_gram383_left_eq : splitChild? row12112Orientation.signs box12112_22_gram383_run0 0 0 3 6 (-64533081944977) false = box12112_22_gram383_left := by decide +kernel

private def box12112_22_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram383_run0 0 0 3 6 (-64533081944977) true).map Grid.toRows)
private def box12112_22_gram383_right : Option (Grid 12) := box12112_22_gram383_rightRows.map Grid.ofRows
private theorem box12112_22_gram383_right_eq : splitChild? row12112Orientation.signs box12112_22_gram383_run0 0 0 3 6 (-64533081944977) true = box12112_22_gram383_right := by decide +kernel

private def box12112_22_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram383_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_22_gram384_run0 : Option (Grid 12) := box12112_22_gram384_run0Rows.map Grid.ofRows
private theorem box12112_22_gram384_run0_eq : (box12112_22_gram383_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_22_gram384_run0 := by decide +kernel

private theorem box12112_22_gram384_run : box12112_22_gram383_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_22_gram384_run0 :=
  box12112_22_gram384_run0_eq

def box12112_22_gram384 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_22_gram384_checked : box12112_22_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram384_run (by decide +kernel)

private def box12112_22_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram383_right.bind (run row12112Orientation.signs 11 0x82969285956395825382956286328296926393626532))).map Grid.toRows)
private def box12112_22_gram385_run0 : Option (Grid 12) := box12112_22_gram385_run0Rows.map Grid.ofRows
private theorem box12112_22_gram385_run0_eq : (box12112_22_gram383_right.bind (run row12112Orientation.signs 11 0x82969285956395825382956286328296926393626532)) = box12112_22_gram385_run0 := by decide +kernel

private theorem box12112_22_gram385_run : box12112_22_gram383_right.bind (run row12112Orientation.signs 11 0x82969285956395825382956286328296926393626532) = box12112_22_gram385_run0 :=
  box12112_22_gram385_run0_eq

def box12112_22_gram385 : Tree 12 := .close 11 0x82969285956395825382956286328296926393626532
private theorem box12112_22_gram385_checked : box12112_22_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram385_run (by decide +kernel)

def box12112_22_gram383 : Tree 12 := .split 8 0x92719182813292718173713272832130 3 6 (-64533081944977) box12112_22_gram384 box12112_22_gram385
private theorem box12112_22_gram383_checked : box12112_22_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram383_run box12112_22_gram383_left_eq box12112_22_gram383_right_eq box12112_22_gram384_checked box12112_22_gram385_checked

private def box12112_22_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram382_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_22_gram386_run0 : Option (Grid 12) := box12112_22_gram386_run0Rows.map Grid.ofRows
private theorem box12112_22_gram386_run0_eq : (box12112_22_gram382_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_22_gram386_run0 := by decide +kernel

private theorem box12112_22_gram386_run : box12112_22_gram382_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_22_gram386_run0 :=
  box12112_22_gram386_run0_eq

def box12112_22_gram386 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_22_gram386_checked : box12112_22_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram382_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram386_run (by decide +kernel)

def box12112_22_gram382 : Tree 12 := .split 2 0x72838632 2 3 (73543157803229) box12112_22_gram383 box12112_22_gram386
private theorem box12112_22_gram382_checked : box12112_22_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram381_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram382_run box12112_22_gram382_left_eq box12112_22_gram382_right_eq box12112_22_gram383_checked box12112_22_gram386_checked

private theorem box12112_22_gram387_run : box12112_22_gram381_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram381_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram381_right

private def box12112_22_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram381_right 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram387_left : Option (Grid 12) := box12112_22_gram387_leftRows.map Grid.ofRows
private theorem box12112_22_gram387_left_eq : splitChild? row12112Orientation.signs box12112_22_gram381_right 0 0 2 3 (73543157803229) false = box12112_22_gram387_left := by decide +kernel

private def box12112_22_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram381_right 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram387_right : Option (Grid 12) := box12112_22_gram387_rightRows.map Grid.ofRows
private theorem box12112_22_gram387_right_eq : splitChild? row12112Orientation.signs box12112_22_gram381_right 0 0 2 3 (73543157803229) true = box12112_22_gram387_right := by decide +kernel

private def box12112_22_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram387_left.bind (run row12112Orientation.signs 15 0x956292839362928393629271421072835163538251628652653261322130))).map Grid.toRows)
private def box12112_22_gram388_run0 : Option (Grid 12) := box12112_22_gram388_run0Rows.map Grid.ofRows
private theorem box12112_22_gram388_run0_eq : (box12112_22_gram387_left.bind (run row12112Orientation.signs 15 0x956292839362928393629271421072835163538251628652653261322130)) = box12112_22_gram388_run0 := by decide +kernel

private theorem box12112_22_gram388_run : box12112_22_gram387_left.bind (run row12112Orientation.signs 15 0x956292839362928393629271421072835163538251628652653261322130) = box12112_22_gram388_run0 :=
  box12112_22_gram388_run0_eq

private def box12112_22_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram388_run0 0 0 3 6 (-64533081944977) false).map Grid.toRows)
private def box12112_22_gram388_left : Option (Grid 12) := box12112_22_gram388_leftRows.map Grid.ofRows
private theorem box12112_22_gram388_left_eq : splitChild? row12112Orientation.signs box12112_22_gram388_run0 0 0 3 6 (-64533081944977) false = box12112_22_gram388_left := by decide +kernel

private def box12112_22_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram388_run0 0 0 3 6 (-64533081944977) true).map Grid.toRows)
private def box12112_22_gram388_right : Option (Grid 12) := box12112_22_gram388_rightRows.map Grid.ofRows
private theorem box12112_22_gram388_right_eq : splitChild? row12112Orientation.signs box12112_22_gram388_run0 0 0 3 6 (-64533081944977) true = box12112_22_gram388_right := by decide +kernel

private def box12112_22_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram388_left.bind (run row12112Orientation.signs 32 0x9683869293628652659882969286928595638692958286526598829692859563659895636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532))).map Grid.toRows)
private def box12112_22_gram389_run0 : Option (Grid 12) := box12112_22_gram389_run0Rows.map Grid.ofRows
private theorem box12112_22_gram389_run0_eq : (box12112_22_gram388_left.bind (run row12112Orientation.signs 32 0x9683869293628652659882969286928595638692958286526598829692859563659895636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532)) = box12112_22_gram389_run0 := by decide +kernel

private def box12112_22_gram389_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram389_run0.bind (run row12112Orientation.signs 8 0x96838692936286526598829692869285))).map Grid.toRows)
private def box12112_22_gram389_run32 : Option (Grid 12) := box12112_22_gram389_run32Rows.map Grid.ofRows
private theorem box12112_22_gram389_run32_eq : (box12112_22_gram389_run0.bind (run row12112Orientation.signs 8 0x96838692936286526598829692869285)) = box12112_22_gram389_run32 := by decide +kernel

private theorem box12112_22_gram389_run : box12112_22_gram388_left.bind (run row12112Orientation.signs 40 0x9683869293628652659882969286928595638692958286526598829692859563659895636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532) = box12112_22_gram389_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x9683869293628652659882969286928595638692958286526598829692859563659895636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532 box12112_22_gram389_run0_eq (box12112_22_gram389_run32_eq)

def box12112_22_gram389 : Tree 12 := .close 40 0x9683869293628652659882969286928595638692958286526598829692859563659895636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532
private theorem box12112_22_gram389_checked : box12112_22_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram389_run (by decide +kernel)

private def box12112_22_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram388_right.bind (run row12112Orientation.signs 4 0x9286936286326132))).map Grid.toRows)
private def box12112_22_gram390_run0 : Option (Grid 12) := box12112_22_gram390_run0Rows.map Grid.ofRows
private theorem box12112_22_gram390_run0_eq : (box12112_22_gram388_right.bind (run row12112Orientation.signs 4 0x9286936286326132)) = box12112_22_gram390_run0 := by decide +kernel

private theorem box12112_22_gram390_run : box12112_22_gram388_right.bind (run row12112Orientation.signs 4 0x9286936286326132) = box12112_22_gram390_run0 :=
  box12112_22_gram390_run0_eq

private def box12112_22_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram390_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram390_left : Option (Grid 12) := box12112_22_gram390_leftRows.map Grid.ofRows
private theorem box12112_22_gram390_left_eq : splitChild? row12112Orientation.signs box12112_22_gram390_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram390_left := by decide +kernel

private def box12112_22_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram390_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram390_right : Option (Grid 12) := box12112_22_gram390_rightRows.map Grid.ofRows
private theorem box12112_22_gram390_right_eq : splitChild? row12112Orientation.signs box12112_22_gram390_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram390_right := by decide +kernel

private def box12112_22_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram390_left.bind (run row12112Orientation.signs 23 0x61946482865284914251659854968296928595638692958291829362928692859563658293825382518286328132))).map Grid.toRows)
private def box12112_22_gram391_run0 : Option (Grid 12) := box12112_22_gram391_run0Rows.map Grid.ofRows
private theorem box12112_22_gram391_run0_eq : (box12112_22_gram390_left.bind (run row12112Orientation.signs 23 0x61946482865284914251659854968296928595638692958291829362928692859563658293825382518286328132)) = box12112_22_gram391_run0 := by decide +kernel

private theorem box12112_22_gram391_run : box12112_22_gram390_left.bind (run row12112Orientation.signs 23 0x61946482865284914251659854968296928595638692958291829362928692859563658293825382518286328132) = box12112_22_gram391_run0 :=
  box12112_22_gram391_run0_eq

def box12112_22_gram391 : Tree 12 := .close 23 0x61946482865284914251659854968296928595638692958291829362928692859563658293825382518286328132
private theorem box12112_22_gram391_checked : box12112_22_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram390_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram391_run (by decide +kernel)

private def box12112_22_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram390_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658293825382918251828132))).map Grid.toRows)
private def box12112_22_gram392_run0 : Option (Grid 12) := box12112_22_gram392_run0Rows.map Grid.ofRows
private theorem box12112_22_gram392_run0_eq : (box12112_22_gram390_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658293825382918251828132)) = box12112_22_gram392_run0 := by decide +kernel

private theorem box12112_22_gram392_run : box12112_22_gram390_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658293825382918251828132) = box12112_22_gram392_run0 :=
  box12112_22_gram392_run0_eq

def box12112_22_gram392 : Tree 12 := .close 17 0x61949184645354824381425184215496428595639582658293825382918251828132
private theorem box12112_22_gram392_checked : box12112_22_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram390_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram392_run (by decide +kernel)

def box12112_22_gram390 : Tree 12 := .split 4 0x9286936286326132 2 8 (-82539853424831) box12112_22_gram391 box12112_22_gram392
private theorem box12112_22_gram390_checked : box12112_22_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram388_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram390_run box12112_22_gram390_left_eq box12112_22_gram390_right_eq box12112_22_gram391_checked box12112_22_gram392_checked

def box12112_22_gram388 : Tree 12 := .split 15 0x956292839362928393629271421072835163538251628652653261322130 3 6 (-64533081944977) box12112_22_gram389 box12112_22_gram390
private theorem box12112_22_gram388_checked : box12112_22_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram388_run box12112_22_gram388_left_eq box12112_22_gram388_right_eq box12112_22_gram389_checked box12112_22_gram390_checked

private def box12112_22_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram387_right.bind (run row12112Orientation.signs 14 0x90219182703292717283718350635382863265328132803260322130))).map Grid.toRows)
private def box12112_22_gram393_run0 : Option (Grid 12) := box12112_22_gram393_run0Rows.map Grid.ofRows
private theorem box12112_22_gram393_run0_eq : (box12112_22_gram387_right.bind (run row12112Orientation.signs 14 0x90219182703292717283718350635382863265328132803260322130)) = box12112_22_gram393_run0 := by decide +kernel

private theorem box12112_22_gram393_run : box12112_22_gram387_right.bind (run row12112Orientation.signs 14 0x90219182703292717283718350635382863265328132803260322130) = box12112_22_gram393_run0 :=
  box12112_22_gram393_run0_eq

private def box12112_22_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram393_run0 0 0 3 6 (-64533081944977) false).map Grid.toRows)
private def box12112_22_gram393_left : Option (Grid 12) := box12112_22_gram393_leftRows.map Grid.ofRows
private theorem box12112_22_gram393_left_eq : splitChild? row12112Orientation.signs box12112_22_gram393_run0 0 0 3 6 (-64533081944977) false = box12112_22_gram393_left := by decide +kernel

private def box12112_22_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram393_run0 0 0 3 6 (-64533081944977) true).map Grid.toRows)
private def box12112_22_gram393_right : Option (Grid 12) := box12112_22_gram393_rightRows.map Grid.ofRows
private theorem box12112_22_gram393_right_eq : splitChild? row12112Orientation.signs box12112_22_gram393_run0 0 0 3 6 (-64533081944977) true = box12112_22_gram393_right := by decide +kernel

private def box12112_22_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram393_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_22_gram394_run0 : Option (Grid 12) := box12112_22_gram394_run0Rows.map Grid.ofRows
private theorem box12112_22_gram394_run0_eq : (box12112_22_gram393_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_22_gram394_run0 := by decide +kernel

private theorem box12112_22_gram394_run : box12112_22_gram393_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_22_gram394_run0 :=
  box12112_22_gram394_run0_eq

def box12112_22_gram394 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_22_gram394_checked : box12112_22_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram394_run (by decide +kernel)

private def box12112_22_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram393_right.bind (run row12112Orientation.signs 32 0x986286528690659882969286928595638063958265829052503290718690659853989285956395829182956293629062927190719286918286329286867365326032))).map Grid.toRows)
private def box12112_22_gram395_run0 : Option (Grid 12) := box12112_22_gram395_run0Rows.map Grid.ofRows
private theorem box12112_22_gram395_run0_eq : (box12112_22_gram393_right.bind (run row12112Orientation.signs 32 0x986286528690659882969286928595638063958265829052503290718690659853989285956395829182956293629062927190719286918286329286867365326032)) = box12112_22_gram395_run0 := by decide +kernel

private def box12112_22_gram395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram395_run0.bind (run row12112Orientation.signs 1 0x9862))).map Grid.toRows)
private def box12112_22_gram395_run32 : Option (Grid 12) := box12112_22_gram395_run32Rows.map Grid.ofRows
private theorem box12112_22_gram395_run32_eq : (box12112_22_gram395_run0.bind (run row12112Orientation.signs 1 0x9862)) = box12112_22_gram395_run32 := by decide +kernel

private theorem box12112_22_gram395_run : box12112_22_gram393_right.bind (run row12112Orientation.signs 33 0x986286528690659882969286928595638063958265829052503290718690659853989285956395829182956293629062927190719286918286329286867365326032) = box12112_22_gram395_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x986286528690659882969286928595638063958265829052503290718690659853989285956395829182956293629062927190719286918286329286867365326032 box12112_22_gram395_run0_eq (box12112_22_gram395_run32_eq)

def box12112_22_gram395 : Tree 12 := .close 33 0x986286528690659882969286928595638063958265829052503290718690659853989285956395829182956293629062927190719286918286329286867365326032
private theorem box12112_22_gram395_checked : box12112_22_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram395_run (by decide +kernel)

def box12112_22_gram393 : Tree 12 := .split 14 0x90219182703292717283718350635382863265328132803260322130 3 6 (-64533081944977) box12112_22_gram394 box12112_22_gram395
private theorem box12112_22_gram393_checked : box12112_22_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram393_run box12112_22_gram393_left_eq box12112_22_gram393_right_eq box12112_22_gram394_checked box12112_22_gram395_checked

def box12112_22_gram387 : Tree 12 := .split 0 0x0 2 3 (73543157803229) box12112_22_gram388 box12112_22_gram393
private theorem box12112_22_gram387_checked : box12112_22_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram387_run box12112_22_gram387_left_eq box12112_22_gram387_right_eq box12112_22_gram388_checked box12112_22_gram393_checked

def box12112_22_gram381 : Tree 12 := .split 3 0x613072636032 2 8 (-93948630028777) box12112_22_gram382 box12112_22_gram387
private theorem box12112_22_gram381_checked : box12112_22_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram381_run box12112_22_gram381_left_eq box12112_22_gram381_right_eq box12112_22_gram382_checked box12112_22_gram387_checked

private def box12112_22_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram380_right.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_22_gram396_run0 : Option (Grid 12) := box12112_22_gram396_run0Rows.map Grid.ofRows
private theorem box12112_22_gram396_run0_eq : (box12112_22_gram380_right.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_22_gram396_run0 := by decide +kernel

private theorem box12112_22_gram396_run : box12112_22_gram380_right.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_22_gram396_run0 :=
  box12112_22_gram396_run0_eq

private def box12112_22_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram396_run0 0 0 2 8 (-93948630028777) false).map Grid.toRows)
private def box12112_22_gram396_left : Option (Grid 12) := box12112_22_gram396_leftRows.map Grid.ofRows
private theorem box12112_22_gram396_left_eq : splitChild? row12112Orientation.signs box12112_22_gram396_run0 0 0 2 8 (-93948630028777) false = box12112_22_gram396_left := by decide +kernel

private def box12112_22_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram396_run0 0 0 2 8 (-93948630028777) true).map Grid.toRows)
private def box12112_22_gram396_right : Option (Grid 12) := box12112_22_gram396_rightRows.map Grid.ofRows
private theorem box12112_22_gram396_right_eq : splitChild? row12112Orientation.signs box12112_22_gram396_run0 0 0 2 8 (-93948630028777) true = box12112_22_gram396_right := by decide +kernel

private theorem box12112_22_gram397_run : box12112_22_gram396_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram396_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram396_left

private def box12112_22_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram396_left 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram397_left : Option (Grid 12) := box12112_22_gram397_leftRows.map Grid.ofRows
private theorem box12112_22_gram397_left_eq : splitChild? row12112Orientation.signs box12112_22_gram396_left 0 0 2 3 (73543157803229) false = box12112_22_gram397_left := by decide +kernel

private def box12112_22_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram396_left 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram397_right : Option (Grid 12) := box12112_22_gram397_rightRows.map Grid.ofRows
private theorem box12112_22_gram397_right_eq : splitChild? row12112Orientation.signs box12112_22_gram396_left 0 0 2 3 (73543157803229) true = box12112_22_gram397_right := by decide +kernel

private def box12112_22_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram397_left.bind (run row12112Orientation.signs 10 0x8173713272835162506265326132513260322130))).map Grid.toRows)
private def box12112_22_gram398_run0 : Option (Grid 12) := box12112_22_gram398_run0Rows.map Grid.ofRows
private theorem box12112_22_gram398_run0_eq : (box12112_22_gram397_left.bind (run row12112Orientation.signs 10 0x8173713272835162506265326132513260322130)) = box12112_22_gram398_run0 := by decide +kernel

private theorem box12112_22_gram398_run : box12112_22_gram397_left.bind (run row12112Orientation.signs 10 0x8173713272835162506265326132513260322130) = box12112_22_gram398_run0 :=
  box12112_22_gram398_run0_eq

private def box12112_22_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram398_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram398_left : Option (Grid 12) := box12112_22_gram398_leftRows.map Grid.ofRows
private theorem box12112_22_gram398_left_eq : splitChild? row12112Orientation.signs box12112_22_gram398_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram398_left := by decide +kernel

private def box12112_22_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram398_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram398_right : Option (Grid 12) := box12112_22_gram398_rightRows.map Grid.ofRows
private theorem box12112_22_gram398_right_eq : splitChild? row12112Orientation.signs box12112_22_gram398_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram398_right := by decide +kernel

private def box12112_22_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram398_left.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_22_gram399_run0 : Option (Grid 12) := box12112_22_gram399_run0Rows.map Grid.ofRows
private theorem box12112_22_gram399_run0_eq : (box12112_22_gram398_left.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_22_gram399_run0 := by decide +kernel

private theorem box12112_22_gram399_run : box12112_22_gram398_left.bind (run row12112Orientation.signs 2 0x86736532) = box12112_22_gram399_run0 :=
  box12112_22_gram399_run0_eq

private def box12112_22_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram399_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram399_left : Option (Grid 12) := box12112_22_gram399_leftRows.map Grid.ofRows
private theorem box12112_22_gram399_left_eq : splitChild? row12112Orientation.signs box12112_22_gram399_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram399_left := by decide +kernel

private def box12112_22_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram399_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram399_right : Option (Grid 12) := box12112_22_gram399_rightRows.map Grid.ofRows
private theorem box12112_22_gram399_right_eq : splitChild? row12112Orientation.signs box12112_22_gram399_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram399_right := by decide +kernel

private def box12112_22_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram399_left.bind (run row12112Orientation.signs 13 0x8296928692859563956293629271728365825382918286328132))).map Grid.toRows)
private def box12112_22_gram400_run0 : Option (Grid 12) := box12112_22_gram400_run0Rows.map Grid.ofRows
private theorem box12112_22_gram400_run0_eq : (box12112_22_gram399_left.bind (run row12112Orientation.signs 13 0x8296928692859563956293629271728365825382918286328132)) = box12112_22_gram400_run0 := by decide +kernel

private theorem box12112_22_gram400_run : box12112_22_gram399_left.bind (run row12112Orientation.signs 13 0x8296928692859563956293629271728365825382918286328132) = box12112_22_gram400_run0 :=
  box12112_22_gram400_run0_eq

def box12112_22_gram400 : Tree 12 := .close 13 0x8296928692859563956293629271728365825382918286328132
private theorem box12112_22_gram400_checked : box12112_22_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram399_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram400_run (by decide +kernel)

private def box12112_22_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram399_right.bind (run row12112Orientation.signs 21 0x843184214321429664828491425154969563918295629362927192864285658253829182518286328132))).map Grid.toRows)
private def box12112_22_gram401_run0 : Option (Grid 12) := box12112_22_gram401_run0Rows.map Grid.ofRows
private theorem box12112_22_gram401_run0_eq : (box12112_22_gram399_right.bind (run row12112Orientation.signs 21 0x843184214321429664828491425154969563918295629362927192864285658253829182518286328132)) = box12112_22_gram401_run0 := by decide +kernel

private theorem box12112_22_gram401_run : box12112_22_gram399_right.bind (run row12112Orientation.signs 21 0x843184214321429664828491425154969563918295629362927192864285658253829182518286328132) = box12112_22_gram401_run0 :=
  box12112_22_gram401_run0_eq

def box12112_22_gram401 : Tree 12 := .close 21 0x843184214321429664828491425154969563918295629362927192864285658253829182518286328132
private theorem box12112_22_gram401_checked : box12112_22_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram401_run (by decide +kernel)

def box12112_22_gram399 : Tree 12 := .split 2 0x86736532 2 8 (-105357406632723) box12112_22_gram400 box12112_22_gram401
private theorem box12112_22_gram399_checked : box12112_22_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram398_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram399_run box12112_22_gram399_left_eq box12112_22_gram399_right_eq box12112_22_gram400_checked box12112_22_gram401_checked

private def box12112_22_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram398_right.bind (run row12112Orientation.signs 3 0x865265326132))).map Grid.toRows)
private def box12112_22_gram402_run0 : Option (Grid 12) := box12112_22_gram402_run0Rows.map Grid.ofRows
private theorem box12112_22_gram402_run0_eq : (box12112_22_gram398_right.bind (run row12112Orientation.signs 3 0x865265326132)) = box12112_22_gram402_run0 := by decide +kernel

private theorem box12112_22_gram402_run : box12112_22_gram398_right.bind (run row12112Orientation.signs 3 0x865265326132) = box12112_22_gram402_run0 :=
  box12112_22_gram402_run0_eq

private def box12112_22_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram402_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram402_left : Option (Grid 12) := box12112_22_gram402_leftRows.map Grid.ofRows
private theorem box12112_22_gram402_left_eq : splitChild? row12112Orientation.signs box12112_22_gram402_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram402_left := by decide +kernel

private def box12112_22_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram402_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram402_right : Option (Grid 12) := box12112_22_gram402_rightRows.map Grid.ofRows
private theorem box12112_22_gram402_right_eq : splitChild? row12112Orientation.signs box12112_22_gram402_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram402_right := by decide +kernel

private def box12112_22_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram402_left.bind (run row12112Orientation.signs 31 0x8421849042104296819692869186619440818690648090868491907191829082905280327032503292719586928672838063658253829182508286328132))).map Grid.toRows)
private def box12112_22_gram403_run0 : Option (Grid 12) := box12112_22_gram403_run0Rows.map Grid.ofRows
private theorem box12112_22_gram403_run0_eq : (box12112_22_gram402_left.bind (run row12112Orientation.signs 31 0x8421849042104296819692869186619440818690648090868491907191829082905280327032503292719586928672838063658253829182508286328132)) = box12112_22_gram403_run0 := by decide +kernel

private theorem box12112_22_gram403_run : box12112_22_gram402_left.bind (run row12112Orientation.signs 31 0x8421849042104296819692869186619440818690648090868491907191829082905280327032503292719586928672838063658253829182508286328132) = box12112_22_gram403_run0 :=
  box12112_22_gram403_run0_eq

def box12112_22_gram403 : Tree 12 := .close 31 0x8421849042104296819692869186619440818690648090868491907191829082905280327032503292719586928672838063658253829182508286328132
private theorem box12112_22_gram403_checked : box12112_22_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram402_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram403_run (by decide +kernel)

private def box12112_22_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram402_right.bind (run row12112Orientation.signs 32 0x61a4a6b3a653b372a132a321a3b6a285b263a653a821a321a3b7a285a352a821a285b372a821a251a194b2639182b3729286b2767683728365825382518286328132))).map Grid.toRows)
private def box12112_22_gram404_run0 : Option (Grid 12) := box12112_22_gram404_run0Rows.map Grid.ofRows
private theorem box12112_22_gram404_run0_eq : (box12112_22_gram402_right.bind (run row12112Orientation.signs 32 0x61a4a6b3a653b372a132a321a3b6a285b263a653a821a321a3b7a285a352a821a285b372a821a251a194b2639182b3729286b2767683728365825382518286328132)) = box12112_22_gram404_run0 := by decide +kernel

private def box12112_22_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram404_run0.bind (run row12112Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box12112_22_gram404_run32 : Option (Grid 12) := box12112_22_gram404_run32Rows.map Grid.ofRows
private theorem box12112_22_gram404_run32_eq : (box12112_22_gram404_run0.bind (run row12112Orientation.signs 1 0x61a4)) = box12112_22_gram404_run32 := by decide +kernel

private theorem box12112_22_gram404_run : box12112_22_gram402_right.bind (run row12112Orientation.signs 33 0x61a4a6b3a653b372a132a321a3b6a285b263a653a821a321a3b7a285a352a821a285b372a821a251a194b2639182b3729286b2767683728365825382518286328132) = box12112_22_gram404_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x61a4a6b3a653b372a132a321a3b6a285b263a653a821a321a3b7a285a352a821a285b372a821a251a194b2639182b3729286b2767683728365825382518286328132 box12112_22_gram404_run0_eq (box12112_22_gram404_run32_eq)

def box12112_22_gram404 : Tree 12 := .close 33 0x61a4a6b3a653b372a132a321a3b6a285b263a653a821a321a3b7a285a352a821a285b372a821a251a194b2639182b3729286b2767683728365825382518286328132
private theorem box12112_22_gram404_checked : box12112_22_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram402_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram404_run (by decide +kernel)

def box12112_22_gram402 : Tree 12 := .split 3 0x865265326132 2 8 (-105357406632723) box12112_22_gram403 box12112_22_gram404
private theorem box12112_22_gram402_checked : box12112_22_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram398_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram402_run box12112_22_gram402_left_eq box12112_22_gram402_right_eq box12112_22_gram403_checked box12112_22_gram404_checked

def box12112_22_gram398 : Tree 12 := .split 10 0x8173713272835162506265326132513260322130 3 6 (-40831388204697) box12112_22_gram399 box12112_22_gram402
private theorem box12112_22_gram398_checked : box12112_22_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram398_run box12112_22_gram398_left_eq box12112_22_gram398_right_eq box12112_22_gram399_checked box12112_22_gram402_checked

private def box12112_22_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram397_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130))).map Grid.toRows)
private def box12112_22_gram405_run0 : Option (Grid 12) := box12112_22_gram405_run0Rows.map Grid.ofRows
private theorem box12112_22_gram405_run0_eq : (box12112_22_gram397_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130)) = box12112_22_gram405_run0 := by decide +kernel

private theorem box12112_22_gram405_run : box12112_22_gram397_right.bind (run row12112Orientation.signs 8 0x92719183936292717283863281322130) = box12112_22_gram405_run0 :=
  box12112_22_gram405_run0_eq

private def box12112_22_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram405_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram405_left : Option (Grid 12) := box12112_22_gram405_leftRows.map Grid.ofRows
private theorem box12112_22_gram405_left_eq : splitChild? row12112Orientation.signs box12112_22_gram405_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram405_left := by decide +kernel

private def box12112_22_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram405_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram405_right : Option (Grid 12) := box12112_22_gram405_rightRows.map Grid.ofRows
private theorem box12112_22_gram405_right_eq : splitChild? row12112Orientation.signs box12112_22_gram405_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram405_right := by decide +kernel

private def box12112_22_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram405_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532))).map Grid.toRows)
private def box12112_22_gram406_run0 : Option (Grid 12) := box12112_22_gram406_run0Rows.map Grid.ofRows
private theorem box12112_22_gram406_run0_eq : (box12112_22_gram405_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532)) = box12112_22_gram406_run0 := by decide +kernel

private theorem box12112_22_gram406_run : box12112_22_gram405_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532) = box12112_22_gram406_run0 :=
  box12112_22_gram406_run0_eq

def box12112_22_gram406 : Tree 12 := .close 7 0x8296928692858673956286326532
private theorem box12112_22_gram406_checked : box12112_22_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram405_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram406_run (by decide +kernel)

private def box12112_22_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram405_right.bind (run row12112Orientation.signs 2 0x86736032))).map Grid.toRows)
private def box12112_22_gram407_run0 : Option (Grid 12) := box12112_22_gram407_run0Rows.map Grid.ofRows
private theorem box12112_22_gram407_run0_eq : (box12112_22_gram405_right.bind (run row12112Orientation.signs 2 0x86736032)) = box12112_22_gram407_run0 := by decide +kernel

private theorem box12112_22_gram407_run : box12112_22_gram405_right.bind (run row12112Orientation.signs 2 0x86736032) = box12112_22_gram407_run0 :=
  box12112_22_gram407_run0_eq

private def box12112_22_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram407_run0 0 0 2 8 (-105357406632723) false).map Grid.toRows)
private def box12112_22_gram407_left : Option (Grid 12) := box12112_22_gram407_leftRows.map Grid.ofRows
private theorem box12112_22_gram407_left_eq : splitChild? row12112Orientation.signs box12112_22_gram407_run0 0 0 2 8 (-105357406632723) false = box12112_22_gram407_left := by decide +kernel

private def box12112_22_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram407_run0 0 0 2 8 (-105357406632723) true).map Grid.toRows)
private def box12112_22_gram407_right : Option (Grid 12) := box12112_22_gram407_rightRows.map Grid.ofRows
private theorem box12112_22_gram407_right_eq : splitChild? row12112Orientation.signs box12112_22_gram407_run0 0 0 2 8 (-105357406632723) true = box12112_22_gram407_right := by decide +kernel

private def box12112_22_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram407_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_22_gram408_run0 : Option (Grid 12) := box12112_22_gram408_run0Rows.map Grid.ofRows
private theorem box12112_22_gram408_run0_eq : (box12112_22_gram407_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_22_gram408_run0 := by decide +kernel

private theorem box12112_22_gram408_run : box12112_22_gram407_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_22_gram408_run0 :=
  box12112_22_gram408_run0_eq

def box12112_22_gram408 : Tree 12 := .close 2 0x82968632
private theorem box12112_22_gram408_checked : box12112_22_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram408_run (by decide +kernel)

private def box12112_22_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram407_right.bind (run row12112Orientation.signs 29 0x98628652927186906598829692869073806391829562936286328132927190719286918386738173936290627632653271327032928672838132))).map Grid.toRows)
private def box12112_22_gram409_run0 : Option (Grid 12) := box12112_22_gram409_run0Rows.map Grid.ofRows
private theorem box12112_22_gram409_run0_eq : (box12112_22_gram407_right.bind (run row12112Orientation.signs 29 0x98628652927186906598829692869073806391829562936286328132927190719286918386738173936290627632653271327032928672838132)) = box12112_22_gram409_run0 := by decide +kernel

private theorem box12112_22_gram409_run : box12112_22_gram407_right.bind (run row12112Orientation.signs 29 0x98628652927186906598829692869073806391829562936286328132927190719286918386738173936290627632653271327032928672838132) = box12112_22_gram409_run0 :=
  box12112_22_gram409_run0_eq

def box12112_22_gram409 : Tree 12 := .close 29 0x98628652927186906598829692869073806391829562936286328132927190719286918386738173936290627632653271327032928672838132
private theorem box12112_22_gram409_checked : box12112_22_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram407_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram409_run (by decide +kernel)

def box12112_22_gram407 : Tree 12 := .split 2 0x86736032 2 8 (-105357406632723) box12112_22_gram408 box12112_22_gram409
private theorem box12112_22_gram407_checked : box12112_22_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram405_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram407_run box12112_22_gram407_left_eq box12112_22_gram407_right_eq box12112_22_gram408_checked box12112_22_gram409_checked

def box12112_22_gram405 : Tree 12 := .split 8 0x92719183936292717283863281322130 3 6 (-40831388204697) box12112_22_gram406 box12112_22_gram407
private theorem box12112_22_gram405_checked : box12112_22_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram405_run box12112_22_gram405_left_eq box12112_22_gram405_right_eq box12112_22_gram406_checked box12112_22_gram407_checked

def box12112_22_gram397 : Tree 12 := .split 0 0x0 2 3 (73543157803229) box12112_22_gram398 box12112_22_gram405
private theorem box12112_22_gram397_checked : box12112_22_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram397_run box12112_22_gram397_left_eq box12112_22_gram397_right_eq box12112_22_gram398_checked box12112_22_gram405_checked

private def box12112_22_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram396_right.bind (run row12112Orientation.signs 2 0x42857283))).map Grid.toRows)
private def box12112_22_gram410_run0 : Option (Grid 12) := box12112_22_gram410_run0Rows.map Grid.ofRows
private theorem box12112_22_gram410_run0_eq : (box12112_22_gram396_right.bind (run row12112Orientation.signs 2 0x42857283)) = box12112_22_gram410_run0 := by decide +kernel

private theorem box12112_22_gram410_run : box12112_22_gram396_right.bind (run row12112Orientation.signs 2 0x42857283) = box12112_22_gram410_run0 :=
  box12112_22_gram410_run0_eq

private def box12112_22_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram410_run0 0 0 2 3 (73543157803229) false).map Grid.toRows)
private def box12112_22_gram410_left : Option (Grid 12) := box12112_22_gram410_leftRows.map Grid.ofRows
private theorem box12112_22_gram410_left_eq : splitChild? row12112Orientation.signs box12112_22_gram410_run0 0 0 2 3 (73543157803229) false = box12112_22_gram410_left := by decide +kernel

private def box12112_22_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram410_run0 0 0 2 3 (73543157803229) true).map Grid.toRows)
private def box12112_22_gram410_right : Option (Grid 12) := box12112_22_gram410_rightRows.map Grid.ofRows
private theorem box12112_22_gram410_right_eq : splitChild? row12112Orientation.signs box12112_22_gram410_run0 0 0 2 3 (73543157803229) true = box12112_22_gram410_right := by decide +kernel

private def box12112_22_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram410_left.bind (run row12112Orientation.signs 12 0x4210928351639362b1625162865265326132513292712130))).map Grid.toRows)
private def box12112_22_gram411_run0 : Option (Grid 12) := box12112_22_gram411_run0Rows.map Grid.ofRows
private theorem box12112_22_gram411_run0_eq : (box12112_22_gram410_left.bind (run row12112Orientation.signs 12 0x4210928351639362b1625162865265326132513292712130)) = box12112_22_gram411_run0 := by decide +kernel

private theorem box12112_22_gram411_run : box12112_22_gram410_left.bind (run row12112Orientation.signs 12 0x4210928351639362b1625162865265326132513292712130) = box12112_22_gram411_run0 :=
  box12112_22_gram411_run0_eq

private def box12112_22_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram411_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram411_left : Option (Grid 12) := box12112_22_gram411_leftRows.map Grid.ofRows
private theorem box12112_22_gram411_left_eq : splitChild? row12112Orientation.signs box12112_22_gram411_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram411_left := by decide +kernel

private def box12112_22_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram411_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram411_right : Option (Grid 12) := box12112_22_gram411_rightRows.map Grid.ofRows
private theorem box12112_22_gram411_right_eq : splitChild? row12112Orientation.signs box12112_22_gram411_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram411_right := by decide +kernel

private def box12112_22_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram411_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_22_gram412_run0 : Option (Grid 12) := box12112_22_gram412_run0Rows.map Grid.ofRows
private theorem box12112_22_gram412_run0_eq : (box12112_22_gram411_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_22_gram412_run0 := by decide +kernel

private theorem box12112_22_gram412_run : box12112_22_gram411_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_22_gram412_run0 :=
  box12112_22_gram412_run0_eq

private def box12112_22_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram412_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram412_left : Option (Grid 12) := box12112_22_gram412_leftRows.map Grid.ofRows
private theorem box12112_22_gram412_left_eq : splitChild? row12112Orientation.signs box12112_22_gram412_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram412_left := by decide +kernel

private def box12112_22_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram412_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram412_right : Option (Grid 12) := box12112_22_gram412_rightRows.map Grid.ofRows
private theorem box12112_22_gram412_right_eq : splitChild? row12112Orientation.signs box12112_22_gram412_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram412_right := by decide +kernel

private def box12112_22_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram412_left.bind (run row12112Orientation.signs 17 0x63426432428184618641843143216480431042104081849191829286863281328032))).map Grid.toRows)
private def box12112_22_gram413_run0 : Option (Grid 12) := box12112_22_gram413_run0Rows.map Grid.ofRows
private theorem box12112_22_gram413_run0_eq : (box12112_22_gram412_left.bind (run row12112Orientation.signs 17 0x63426432428184618641843143216480431042104081849191829286863281328032)) = box12112_22_gram413_run0 := by decide +kernel

private theorem box12112_22_gram413_run : box12112_22_gram412_left.bind (run row12112Orientation.signs 17 0x63426432428184618641843143216480431042104081849191829286863281328032) = box12112_22_gram413_run0 :=
  box12112_22_gram413_run0_eq

def box12112_22_gram413 : Tree 12 := .close 17 0x63426432428184618641843143216480431042104081849191829286863281328032
private theorem box12112_22_gram413_checked : box12112_22_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram412_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram413_run (by decide +kernel)

private def box12112_22_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram412_right.bind (run row12112Orientation.signs 18 0x619491846453548291824381425184215496928642859563958265825382518286328132))).map Grid.toRows)
private def box12112_22_gram414_run0 : Option (Grid 12) := box12112_22_gram414_run0Rows.map Grid.ofRows
private theorem box12112_22_gram414_run0_eq : (box12112_22_gram412_right.bind (run row12112Orientation.signs 18 0x619491846453548291824381425184215496928642859563958265825382518286328132)) = box12112_22_gram414_run0 := by decide +kernel

private theorem box12112_22_gram414_run : box12112_22_gram412_right.bind (run row12112Orientation.signs 18 0x619491846453548291824381425184215496928642859563958265825382518286328132) = box12112_22_gram414_run0 :=
  box12112_22_gram414_run0_eq

def box12112_22_gram414 : Tree 12 := .close 18 0x619491846453548291824381425184215496928642859563958265825382518286328132
private theorem box12112_22_gram414_checked : box12112_22_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram414_run (by decide +kernel)

def box12112_22_gram412 : Tree 12 := .split 1 0x6132 2 8 (-82539853424831) box12112_22_gram413 box12112_22_gram414
private theorem box12112_22_gram412_checked : box12112_22_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram412_run box12112_22_gram412_left_eq box12112_22_gram412_right_eq box12112_22_gram413_checked box12112_22_gram414_checked

private def box12112_22_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram411_right.bind (run row12112Orientation.signs 32 0xb3879286b873867376b3b387b873b832b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37676838632))).map Grid.toRows)
private def box12112_22_gram415_run0 : Option (Grid 12) := box12112_22_gram415_run0Rows.map Grid.ofRows
private theorem box12112_22_gram415_run0_eq : (box12112_22_gram411_right.bind (run row12112Orientation.signs 32 0xb3879286b873867376b3b387b873b832b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37676838632)) = box12112_22_gram415_run0 := by decide +kernel

private def box12112_22_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram415_run0.bind (run row12112Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12112_22_gram415_run32 : Option (Grid 12) := box12112_22_gram415_run32Rows.map Grid.ofRows
private theorem box12112_22_gram415_run32_eq : (box12112_22_gram415_run0.bind (run row12112Orientation.signs 1 0xb387)) = box12112_22_gram415_run32 := by decide +kernel

private theorem box12112_22_gram415_run : box12112_22_gram411_right.bind (run row12112Orientation.signs 33 0xb3879286b873867376b3b387b873b832b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37676838632) = box12112_22_gram415_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb3879286b873867376b3b387b873b832b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37676838632 box12112_22_gram415_run0_eq (box12112_22_gram415_run32_eq)

private def box12112_22_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram415_run32 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram415_left : Option (Grid 12) := box12112_22_gram415_leftRows.map Grid.ofRows
private theorem box12112_22_gram415_left_eq : splitChild? row12112Orientation.signs box12112_22_gram415_run32 0 0 2 8 (-82539853424831) false = box12112_22_gram415_left := by decide +kernel

private def box12112_22_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram415_run32 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram415_right : Option (Grid 12) := box12112_22_gram415_rightRows.map Grid.ofRows
private theorem box12112_22_gram415_right_eq : splitChild? row12112Orientation.signs box12112_22_gram415_run32 0 0 2 8 (-82539853424831) true = box12112_22_gram415_right := by decide +kernel

private def box12112_22_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram415_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182b1328132))).map Grid.toRows)
private def box12112_22_gram416_run0 : Option (Grid 12) := box12112_22_gram416_run0Rows.map Grid.ofRows
private theorem box12112_22_gram416_run0_eq : (box12112_22_gram415_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182b1328132)) = box12112_22_gram416_run0 := by decide +kernel

private theorem box12112_22_gram416_run : box12112_22_gram415_left.bind (run row12112Orientation.signs 9 0xb1a5a194b5636582538291825182b1328132) = box12112_22_gram416_run0 :=
  box12112_22_gram416_run0_eq

def box12112_22_gram416 : Tree 12 := .close 9 0xb1a5a194b5636582538291825182b1328132
private theorem box12112_22_gram416_checked : box12112_22_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram415_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram416_run (by decide +kernel)

private def box12112_22_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram415_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132))).map Grid.toRows)
private def box12112_22_gram417_run0 : Option (Grid 12) := box12112_22_gram417_run0Rows.map Grid.ofRows
private theorem box12112_22_gram417_run0_eq : (box12112_22_gram415_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132)) = box12112_22_gram417_run0 := by decide +kernel

private theorem box12112_22_gram417_run : box12112_22_gram415_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56365825382918251828632b1328132) = box12112_22_gram417_run0 :=
  box12112_22_gram417_run0_eq

def box12112_22_gram417 : Tree 12 := .close 10 0xb1a5a194b56365825382918251828632b1328132
private theorem box12112_22_gram417_checked : box12112_22_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram415_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram417_run (by decide +kernel)

def box12112_22_gram415 : Tree 12 := .split 33 0xb3879286b873867376b3b387b873b832b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b37676838632 2 8 (-82539853424831) box12112_22_gram416 box12112_22_gram417
private theorem box12112_22_gram415_checked : box12112_22_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram411_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram415_run box12112_22_gram415_left_eq box12112_22_gram415_right_eq box12112_22_gram416_checked box12112_22_gram417_checked

def box12112_22_gram411 : Tree 12 := .split 12 0x4210928351639362b1625162865265326132513292712130 3 6 (-40831388204697) box12112_22_gram412 box12112_22_gram415
private theorem box12112_22_gram411_checked : box12112_22_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram411_run box12112_22_gram411_left_eq box12112_22_gram411_right_eq box12112_22_gram412_checked box12112_22_gram415_checked

private def box12112_22_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram410_right.bind (run row12112Orientation.signs 5 0x86737032421072832130))).map Grid.toRows)
private def box12112_22_gram418_run0 : Option (Grid 12) := box12112_22_gram418_run0Rows.map Grid.ofRows
private theorem box12112_22_gram418_run0_eq : (box12112_22_gram410_right.bind (run row12112Orientation.signs 5 0x86737032421072832130)) = box12112_22_gram418_run0 := by decide +kernel

private theorem box12112_22_gram418_run : box12112_22_gram410_right.bind (run row12112Orientation.signs 5 0x86737032421072832130) = box12112_22_gram418_run0 :=
  box12112_22_gram418_run0_eq

private def box12112_22_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram418_run0 0 0 3 6 (-40831388204697) false).map Grid.toRows)
private def box12112_22_gram418_left : Option (Grid 12) := box12112_22_gram418_leftRows.map Grid.ofRows
private theorem box12112_22_gram418_left_eq : splitChild? row12112Orientation.signs box12112_22_gram418_run0 0 0 3 6 (-40831388204697) false = box12112_22_gram418_left := by decide +kernel

private def box12112_22_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram418_run0 0 0 3 6 (-40831388204697) true).map Grid.toRows)
private def box12112_22_gram418_right : Option (Grid 12) := box12112_22_gram418_rightRows.map Grid.ofRows
private theorem box12112_22_gram418_right_eq : splitChild? row12112Orientation.signs box12112_22_gram418_run0 0 0 3 6 (-40831388204697) true = box12112_22_gram418_right := by decide +kernel

private def box12112_22_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram418_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_22_gram419_run0 : Option (Grid 12) := box12112_22_gram419_run0Rows.map Grid.ofRows
private theorem box12112_22_gram419_run0_eq : (box12112_22_gram418_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_22_gram419_run0 := by decide +kernel

private theorem box12112_22_gram419_run : box12112_22_gram418_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_22_gram419_run0 :=
  box12112_22_gram419_run0_eq

private def box12112_22_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram419_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram419_left : Option (Grid 12) := box12112_22_gram419_leftRows.map Grid.ofRows
private theorem box12112_22_gram419_left_eq : splitChild? row12112Orientation.signs box12112_22_gram419_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram419_left := by decide +kernel

private def box12112_22_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram419_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram419_right : Option (Grid 12) := box12112_22_gram419_rightRows.map Grid.ofRows
private theorem box12112_22_gram419_right_eq : splitChild? row12112Orientation.signs box12112_22_gram419_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram419_right := by decide +kernel

private def box12112_22_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram419_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_22_gram420_run0 : Option (Grid 12) := box12112_22_gram420_run0Rows.map Grid.ofRows
private theorem box12112_22_gram420_run0_eq : (box12112_22_gram419_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132)) = box12112_22_gram420_run0 := by decide +kernel

private theorem box12112_22_gram420_run : box12112_22_gram419_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132) = box12112_22_gram420_run0 :=
  box12112_22_gram420_run0_eq

def box12112_22_gram420 : Tree 12 := .close 13 0x6321619881968692918292716198928672837183918286328132
private theorem box12112_22_gram420_checked : box12112_22_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram419_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram420_run (by decide +kernel)

private def box12112_22_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram419_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_22_gram421_run0 : Option (Grid 12) := box12112_22_gram421_run0Rows.map Grid.ofRows
private theorem box12112_22_gram421_run0_eq : (box12112_22_gram419_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_22_gram421_run0 := by decide +kernel

private theorem box12112_22_gram421_run : box12112_22_gram419_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_22_gram421_run0 :=
  box12112_22_gram421_run0_eq

def box12112_22_gram421 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_22_gram421_checked : box12112_22_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram419_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram421_run (by decide +kernel)

def box12112_22_gram419 : Tree 12 := .split 1 0x6132 2 8 (-82539853424831) box12112_22_gram420 box12112_22_gram421
private theorem box12112_22_gram419_checked : box12112_22_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram418_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram419_run box12112_22_gram419_left_eq box12112_22_gram419_right_eq box12112_22_gram420_checked box12112_22_gram421_checked

private def box12112_22_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram418_right.bind (run row12112Orientation.signs 6 0x927192868632867376326032))).map Grid.toRows)
private def box12112_22_gram422_run0 : Option (Grid 12) := box12112_22_gram422_run0Rows.map Grid.ofRows
private theorem box12112_22_gram422_run0_eq : (box12112_22_gram418_right.bind (run row12112Orientation.signs 6 0x927192868632867376326032)) = box12112_22_gram422_run0 := by decide +kernel

private theorem box12112_22_gram422_run : box12112_22_gram418_right.bind (run row12112Orientation.signs 6 0x927192868632867376326032) = box12112_22_gram422_run0 :=
  box12112_22_gram422_run0_eq

private def box12112_22_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram422_run0 0 0 2 8 (-82539853424831) false).map Grid.toRows)
private def box12112_22_gram422_left : Option (Grid 12) := box12112_22_gram422_leftRows.map Grid.ofRows
private theorem box12112_22_gram422_left_eq : splitChild? row12112Orientation.signs box12112_22_gram422_run0 0 0 2 8 (-82539853424831) false = box12112_22_gram422_left := by decide +kernel

private def box12112_22_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram422_run0 0 0 2 8 (-82539853424831) true).map Grid.toRows)
private def box12112_22_gram422_right : Option (Grid 12) := box12112_22_gram422_rightRows.map Grid.ofRows
private theorem box12112_22_gram422_right_eq : splitChild? row12112Orientation.signs box12112_22_gram422_run0 0 0 2 8 (-82539853424831) true = box12112_22_gram422_right := by decide +kernel

private def box12112_22_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram422_left.bind (run row12112Orientation.signs 23 0x84318421432142969286648384914391869091829082936290629271907190219286728371839182863281328032))).map Grid.toRows)
private def box12112_22_gram423_run0 : Option (Grid 12) := box12112_22_gram423_run0Rows.map Grid.ofRows
private theorem box12112_22_gram423_run0_eq : (box12112_22_gram422_left.bind (run row12112Orientation.signs 23 0x84318421432142969286648384914391869091829082936290629271907190219286728371839182863281328032)) = box12112_22_gram423_run0 := by decide +kernel

private theorem box12112_22_gram423_run : box12112_22_gram422_left.bind (run row12112Orientation.signs 23 0x84318421432142969286648384914391869091829082936290629271907190219286728371839182863281328032) = box12112_22_gram423_run0 :=
  box12112_22_gram423_run0_eq

def box12112_22_gram423 : Tree 12 := .close 23 0x84318421432142969286648384914391869091829082936290629271907190219286728371839182863281328032
private theorem box12112_22_gram423_checked : box12112_22_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram422_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram423_run (by decide +kernel)

private def box12112_22_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram422_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_22_gram424_run0 : Option (Grid 12) := box12112_22_gram424_run0Rows.map Grid.ofRows
private theorem box12112_22_gram424_run0_eq : (box12112_22_gram422_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_22_gram424_run0 := by decide +kernel

private theorem box12112_22_gram424_run : box12112_22_gram422_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_22_gram424_run0 :=
  box12112_22_gram424_run0_eq

def box12112_22_gram424 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_22_gram424_checked : box12112_22_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram424_run (by decide +kernel)

def box12112_22_gram422 : Tree 12 := .split 6 0x927192868632867376326032 2 8 (-82539853424831) box12112_22_gram423 box12112_22_gram424
private theorem box12112_22_gram422_checked : box12112_22_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram418_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram422_run box12112_22_gram422_left_eq box12112_22_gram422_right_eq box12112_22_gram423_checked box12112_22_gram424_checked

def box12112_22_gram418 : Tree 12 := .split 5 0x86737032421072832130 3 6 (-40831388204697) box12112_22_gram419 box12112_22_gram422
private theorem box12112_22_gram418_checked : box12112_22_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram410_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram418_run box12112_22_gram418_left_eq box12112_22_gram418_right_eq box12112_22_gram419_checked box12112_22_gram422_checked

def box12112_22_gram410 : Tree 12 := .split 2 0x42857283 2 3 (73543157803229) box12112_22_gram411 box12112_22_gram418
private theorem box12112_22_gram410_checked : box12112_22_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram396_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram410_run box12112_22_gram410_left_eq box12112_22_gram410_right_eq box12112_22_gram411_checked box12112_22_gram418_checked

def box12112_22_gram396 : Tree 12 := .split 3 0x613072636032 2 8 (-93948630028777) box12112_22_gram397 box12112_22_gram410
private theorem box12112_22_gram396_checked : box12112_22_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram396_run box12112_22_gram396_left_eq box12112_22_gram396_right_eq box12112_22_gram397_checked box12112_22_gram410_checked

def box12112_22_gram380 : Tree 12 := .split 0 0x0 3 6 (-52682235074837) box12112_22_gram381 box12112_22_gram396
theorem box12112_22_gram380_checked : box12112_22_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram346_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram380_run box12112_22_gram380_left_eq box12112_22_gram380_right_eq box12112_22_gram381_checked box12112_22_gram396_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
