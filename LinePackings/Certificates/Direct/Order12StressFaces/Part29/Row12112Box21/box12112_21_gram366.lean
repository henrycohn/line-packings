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
private theorem box12112_21_gram366_run : box12112_21_gram336_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram336_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram336_right

private def box12112_21_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram336_right 0 0 3 6 (-53188228579910) false).map Grid.toRows)
private def box12112_21_gram366_left : Option (Grid 12) := box12112_21_gram366_leftRows.map Grid.ofRows
private theorem box12112_21_gram366_left_eq : splitChild? row12112Orientation.signs box12112_21_gram336_right 0 0 3 6 (-53188228579910) false = box12112_21_gram366_left := by decide +kernel

private def box12112_21_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram336_right 0 0 3 6 (-53188228579910) true).map Grid.toRows)
private def box12112_21_gram366_right : Option (Grid 12) := box12112_21_gram366_rightRows.map Grid.ofRows
private theorem box12112_21_gram366_right_eq : splitChild? row12112Orientation.signs box12112_21_gram336_right 0 0 3 6 (-53188228579910) true = box12112_21_gram366_right := by decide +kernel

private def box12112_21_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram366_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_21_gram367_run0 : Option (Grid 12) := box12112_21_gram367_run0Rows.map Grid.ofRows
private theorem box12112_21_gram367_run0_eq : (box12112_21_gram366_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_21_gram367_run0 := by decide +kernel

private theorem box12112_21_gram367_run : box12112_21_gram366_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_21_gram367_run0 :=
  box12112_21_gram367_run0_eq

private def box12112_21_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram367_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram367_left : Option (Grid 12) := box12112_21_gram367_leftRows.map Grid.ofRows
private theorem box12112_21_gram367_left_eq : splitChild? row12112Orientation.signs box12112_21_gram367_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram367_left := by decide +kernel

private def box12112_21_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram367_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram367_right : Option (Grid 12) := box12112_21_gram367_rightRows.map Grid.ofRows
private theorem box12112_21_gram367_right_eq : splitChild? row12112Orientation.signs box12112_21_gram367_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram367_right := by decide +kernel

private def box12112_21_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram367_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_21_gram368_run0 : Option (Grid 12) := box12112_21_gram368_run0Rows.map Grid.ofRows
private theorem box12112_21_gram368_run0_eq : (box12112_21_gram367_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_21_gram368_run0 := by decide +kernel

private theorem box12112_21_gram368_run : box12112_21_gram367_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_21_gram368_run0 :=
  box12112_21_gram368_run0_eq

private def box12112_21_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram368_run0 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram368_left : Option (Grid 12) := box12112_21_gram368_leftRows.map Grid.ofRows
private theorem box12112_21_gram368_left_eq : splitChild? row12112Orientation.signs box12112_21_gram368_run0 0 0 2 3 (73100000778758) false = box12112_21_gram368_left := by decide +kernel

private def box12112_21_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram368_run0 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram368_right : Option (Grid 12) := box12112_21_gram368_rightRows.map Grid.ofRows
private theorem box12112_21_gram368_right_eq : splitChild? row12112Orientation.signs box12112_21_gram368_run0 0 0 2 3 (73100000778758) true = box12112_21_gram368_right := by decide +kernel

private def box12112_21_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram368_left.bind (run row12112Orientation.signs 8 0x92719182813292718173713272832130))).map Grid.toRows)
private def box12112_21_gram369_run0 : Option (Grid 12) := box12112_21_gram369_run0Rows.map Grid.ofRows
private theorem box12112_21_gram369_run0_eq : (box12112_21_gram368_left.bind (run row12112Orientation.signs 8 0x92719182813292718173713272832130)) = box12112_21_gram369_run0 := by decide +kernel

private theorem box12112_21_gram369_run : box12112_21_gram368_left.bind (run row12112Orientation.signs 8 0x92719182813292718173713272832130) = box12112_21_gram369_run0 :=
  box12112_21_gram369_run0_eq

private def box12112_21_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram369_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram369_left : Option (Grid 12) := box12112_21_gram369_leftRows.map Grid.ofRows
private theorem box12112_21_gram369_left_eq : splitChild? row12112Orientation.signs box12112_21_gram369_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram369_left := by decide +kernel

private def box12112_21_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram369_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram369_right : Option (Grid 12) := box12112_21_gram369_rightRows.map Grid.ofRows
private theorem box12112_21_gram369_right_eq : splitChild? row12112Orientation.signs box12112_21_gram369_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram369_right := by decide +kernel

private def box12112_21_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram369_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_21_gram370_run0 : Option (Grid 12) := box12112_21_gram370_run0Rows.map Grid.ofRows
private theorem box12112_21_gram370_run0_eq : (box12112_21_gram369_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_21_gram370_run0 := by decide +kernel

private theorem box12112_21_gram370_run : box12112_21_gram369_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_21_gram370_run0 :=
  box12112_21_gram370_run0_eq

def box12112_21_gram370 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_21_gram370_checked : box12112_21_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram370_run (by decide +kernel)

private def box12112_21_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram369_right.bind (run row12112Orientation.signs 10 0x8296928595639582956286328296926393626532))).map Grid.toRows)
private def box12112_21_gram371_run0 : Option (Grid 12) := box12112_21_gram371_run0Rows.map Grid.ofRows
private theorem box12112_21_gram371_run0_eq : (box12112_21_gram369_right.bind (run row12112Orientation.signs 10 0x8296928595639582956286328296926393626532)) = box12112_21_gram371_run0 := by decide +kernel

private theorem box12112_21_gram371_run : box12112_21_gram369_right.bind (run row12112Orientation.signs 10 0x8296928595639582956286328296926393626532) = box12112_21_gram371_run0 :=
  box12112_21_gram371_run0_eq

def box12112_21_gram371 : Tree 12 := .close 10 0x8296928595639582956286328296926393626532
private theorem box12112_21_gram371_checked : box12112_21_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram371_run (by decide +kernel)

def box12112_21_gram369 : Tree 12 := .split 8 0x92719182813292718173713272832130 3 6 (-65053678884214) box12112_21_gram370 box12112_21_gram371
private theorem box12112_21_gram369_checked : box12112_21_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram368_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram369_run box12112_21_gram369_left_eq box12112_21_gram369_right_eq box12112_21_gram370_checked box12112_21_gram371_checked

private def box12112_21_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram368_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_21_gram372_run0 : Option (Grid 12) := box12112_21_gram372_run0Rows.map Grid.ofRows
private theorem box12112_21_gram372_run0_eq : (box12112_21_gram368_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_21_gram372_run0 := by decide +kernel

private theorem box12112_21_gram372_run : box12112_21_gram368_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_21_gram372_run0 :=
  box12112_21_gram372_run0_eq

def box12112_21_gram372 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_21_gram372_checked : box12112_21_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram372_run (by decide +kernel)

def box12112_21_gram368 : Tree 12 := .split 2 0x72838632 2 3 (73100000778758) box12112_21_gram369 box12112_21_gram372
private theorem box12112_21_gram368_checked : box12112_21_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram368_run box12112_21_gram368_left_eq box12112_21_gram368_right_eq box12112_21_gram369_checked box12112_21_gram372_checked

private def box12112_21_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram367_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram373_run0 : Option (Grid 12) := box12112_21_gram373_run0Rows.map Grid.ofRows
private theorem box12112_21_gram373_run0_eq : (box12112_21_gram367_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram373_run0 := by decide +kernel

private theorem box12112_21_gram373_run : box12112_21_gram367_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram373_run0 :=
  box12112_21_gram373_run0_eq

private def box12112_21_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram373_run0 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram373_left : Option (Grid 12) := box12112_21_gram373_leftRows.map Grid.ofRows
private theorem box12112_21_gram373_left_eq : splitChild? row12112Orientation.signs box12112_21_gram373_run0 0 0 2 3 (73100000778758) false = box12112_21_gram373_left := by decide +kernel

private def box12112_21_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram373_run0 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram373_right : Option (Grid 12) := box12112_21_gram373_rightRows.map Grid.ofRows
private theorem box12112_21_gram373_right_eq : splitChild? row12112Orientation.signs box12112_21_gram373_run0 0 0 2 3 (73100000778758) true = box12112_21_gram373_right := by decide +kernel

private def box12112_21_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram373_left.bind (run row12112Orientation.signs 14 0x92839562936242109283516353829362516286526532613292712130))).map Grid.toRows)
private def box12112_21_gram374_run0 : Option (Grid 12) := box12112_21_gram374_run0Rows.map Grid.ofRows
private theorem box12112_21_gram374_run0_eq : (box12112_21_gram373_left.bind (run row12112Orientation.signs 14 0x92839562936242109283516353829362516286526532613292712130)) = box12112_21_gram374_run0 := by decide +kernel

private theorem box12112_21_gram374_run : box12112_21_gram373_left.bind (run row12112Orientation.signs 14 0x92839562936242109283516353829362516286526532613292712130) = box12112_21_gram374_run0 :=
  box12112_21_gram374_run0_eq

private def box12112_21_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram374_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram374_left : Option (Grid 12) := box12112_21_gram374_leftRows.map Grid.ofRows
private theorem box12112_21_gram374_left_eq : splitChild? row12112Orientation.signs box12112_21_gram374_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram374_left := by decide +kernel

private def box12112_21_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram374_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram374_right : Option (Grid 12) := box12112_21_gram374_rightRows.map Grid.ofRows
private theorem box12112_21_gram374_right_eq : splitChild? row12112Orientation.signs box12112_21_gram374_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram374_right := by decide +kernel

private def box12112_21_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram374_left.bind (run row12112Orientation.signs 32 0x9286927692857683728386928652659882969286865265988296928595636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532))).map Grid.toRows)
private def box12112_21_gram375_run0 : Option (Grid 12) := box12112_21_gram375_run0Rows.map Grid.ofRows
private theorem box12112_21_gram375_run0_eq : (box12112_21_gram374_left.bind (run row12112Orientation.signs 32 0x9286927692857683728386928652659882969286865265988296928595636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532)) = box12112_21_gram375_run0 := by decide +kernel

private def box12112_21_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram375_run0.bind (run row12112Orientation.signs 5 0x92869276928576837283))).map Grid.toRows)
private def box12112_21_gram375_run32 : Option (Grid 12) := box12112_21_gram375_run32Rows.map Grid.ofRows
private theorem box12112_21_gram375_run32_eq : (box12112_21_gram375_run0.bind (run row12112Orientation.signs 5 0x92869276928576837283)) = box12112_21_gram375_run32 := by decide +kernel

private theorem box12112_21_gram375_run : box12112_21_gram374_left.bind (run row12112Orientation.signs 37 0x9286927692857683728386928652659882969286865265988296928595636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532) = box12112_21_gram375_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x9286927692857683728386928652659882969286865265988296928595636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532 box12112_21_gram375_run0_eq (box12112_21_gram375_run32_eq)

def box12112_21_gram375 : Tree 12 := .close 37 0x9286927692857683728386928652659882969286865265988296928595636598956365326598539895639582936265326598539895639263958293629286928595639562936286326532
private theorem box12112_21_gram375_checked : box12112_21_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram374_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram375_run (by decide +kernel)

private def box12112_21_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram374_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_21_gram376_run0 : Option (Grid 12) := box12112_21_gram376_run0Rows.map Grid.ofRows
private theorem box12112_21_gram376_run0_eq : (box12112_21_gram374_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_21_gram376_run0 := by decide +kernel

private theorem box12112_21_gram376_run : box12112_21_gram374_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_21_gram376_run0 :=
  box12112_21_gram376_run0_eq

private def box12112_21_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram376_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram376_left : Option (Grid 12) := box12112_21_gram376_leftRows.map Grid.ofRows
private theorem box12112_21_gram376_left_eq : splitChild? row12112Orientation.signs box12112_21_gram376_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram376_left := by decide +kernel

private def box12112_21_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram376_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram376_right : Option (Grid 12) := box12112_21_gram376_rightRows.map Grid.ofRows
private theorem box12112_21_gram376_right_eq : splitChild? row12112Orientation.signs box12112_21_gram376_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram376_right := by decide +kernel

private def box12112_21_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram376_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132))).map Grid.toRows)
private def box12112_21_gram377_run0 : Option (Grid 12) := box12112_21_gram377_run0Rows.map Grid.ofRows
private theorem box12112_21_gram377_run0_eq : (box12112_21_gram376_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132)) = box12112_21_gram377_run0 := by decide +kernel

private theorem box12112_21_gram377_run : box12112_21_gram376_left.bind (run row12112Orientation.signs 17 0x61946482849142515496956386929182936292869285956365825382518286328132) = box12112_21_gram377_run0 :=
  box12112_21_gram377_run0_eq

def box12112_21_gram377 : Tree 12 := .close 17 0x61946482849142515496956386929182936292869285956365825382518286328132
private theorem box12112_21_gram377_checked : box12112_21_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram376_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram377_run (by decide +kernel)

private def box12112_21_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram376_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549692864285956395826582518286328132))).map Grid.toRows)
private def box12112_21_gram378_run0 : Option (Grid 12) := box12112_21_gram378_run0Rows.map Grid.ofRows
private theorem box12112_21_gram378_run0_eq : (box12112_21_gram376_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549692864285956395826582518286328132)) = box12112_21_gram378_run0 := by decide +kernel

private theorem box12112_21_gram378_run : box12112_21_gram376_right.bind (run row12112Orientation.signs 17 0x61949184645354829182438142518421549692864285956395826582518286328132) = box12112_21_gram378_run0 :=
  box12112_21_gram378_run0_eq

def box12112_21_gram378 : Tree 12 := .close 17 0x61949184645354829182438142518421549692864285956395826582518286328132
private theorem box12112_21_gram378_checked : box12112_21_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram376_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram378_run (by decide +kernel)

def box12112_21_gram376 : Tree 12 := .split 1 0x6132 2 8 (-82107188418115) box12112_21_gram377 box12112_21_gram378
private theorem box12112_21_gram376_checked : box12112_21_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram376_run box12112_21_gram376_left_eq box12112_21_gram376_right_eq box12112_21_gram377_checked box12112_21_gram378_checked

def box12112_21_gram374 : Tree 12 := .split 14 0x92839562936242109283516353829362516286526532613292712130 3 6 (-65053678884214) box12112_21_gram375 box12112_21_gram376
private theorem box12112_21_gram374_checked : box12112_21_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram374_run box12112_21_gram374_left_eq box12112_21_gram374_right_eq box12112_21_gram375_checked box12112_21_gram376_checked

private def box12112_21_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram373_right.bind (run row12112Orientation.signs 13 0x9562927170327283718353829182863265328132803292712130))).map Grid.toRows)
private def box12112_21_gram379_run0 : Option (Grid 12) := box12112_21_gram379_run0Rows.map Grid.ofRows
private theorem box12112_21_gram379_run0_eq : (box12112_21_gram373_right.bind (run row12112Orientation.signs 13 0x9562927170327283718353829182863265328132803292712130)) = box12112_21_gram379_run0 := by decide +kernel

private theorem box12112_21_gram379_run : box12112_21_gram373_right.bind (run row12112Orientation.signs 13 0x9562927170327283718353829182863265328132803292712130) = box12112_21_gram379_run0 :=
  box12112_21_gram379_run0_eq

private def box12112_21_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram379_run0 0 0 3 6 (-65053678884214) false).map Grid.toRows)
private def box12112_21_gram379_left : Option (Grid 12) := box12112_21_gram379_leftRows.map Grid.ofRows
private theorem box12112_21_gram379_left_eq : splitChild? row12112Orientation.signs box12112_21_gram379_run0 0 0 3 6 (-65053678884214) false = box12112_21_gram379_left := by decide +kernel

private def box12112_21_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram379_run0 0 0 3 6 (-65053678884214) true).map Grid.toRows)
private def box12112_21_gram379_right : Option (Grid 12) := box12112_21_gram379_rightRows.map Grid.ofRows
private theorem box12112_21_gram379_right_eq : splitChild? row12112Orientation.signs box12112_21_gram379_run0 0 0 3 6 (-65053678884214) true = box12112_21_gram379_right := by decide +kernel

private def box12112_21_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram379_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_21_gram380_run0 : Option (Grid 12) := box12112_21_gram380_run0Rows.map Grid.ofRows
private theorem box12112_21_gram380_run0_eq : (box12112_21_gram379_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_21_gram380_run0 := by decide +kernel

private theorem box12112_21_gram380_run : box12112_21_gram379_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_21_gram380_run0 :=
  box12112_21_gram380_run0_eq

def box12112_21_gram380 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_21_gram380_checked : box12112_21_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram380_run (by decide +kernel)

private def box12112_21_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram379_right.bind (run row12112Orientation.signs 27 0x986286528690659882969285956395829362653290716598539892859563958291829362906292719286918286329286867365326032))).map Grid.toRows)
private def box12112_21_gram381_run0 : Option (Grid 12) := box12112_21_gram381_run0Rows.map Grid.ofRows
private theorem box12112_21_gram381_run0_eq : (box12112_21_gram379_right.bind (run row12112Orientation.signs 27 0x986286528690659882969285956395829362653290716598539892859563958291829362906292719286918286329286867365326032)) = box12112_21_gram381_run0 := by decide +kernel

private theorem box12112_21_gram381_run : box12112_21_gram379_right.bind (run row12112Orientation.signs 27 0x986286528690659882969285956395829362653290716598539892859563958291829362906292719286918286329286867365326032) = box12112_21_gram381_run0 :=
  box12112_21_gram381_run0_eq

def box12112_21_gram381 : Tree 12 := .close 27 0x986286528690659882969285956395829362653290716598539892859563958291829362906292719286918286329286867365326032
private theorem box12112_21_gram381_checked : box12112_21_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram381_run (by decide +kernel)

def box12112_21_gram379 : Tree 12 := .split 13 0x9562927170327283718353829182863265328132803292712130 3 6 (-65053678884214) box12112_21_gram380 box12112_21_gram381
private theorem box12112_21_gram379_checked : box12112_21_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram379_run box12112_21_gram379_left_eq box12112_21_gram379_right_eq box12112_21_gram380_checked box12112_21_gram381_checked

def box12112_21_gram373 : Tree 12 := .split 1 0x7283 2 3 (73100000778758) box12112_21_gram374 box12112_21_gram379
private theorem box12112_21_gram373_checked : box12112_21_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram373_run box12112_21_gram373_left_eq box12112_21_gram373_right_eq box12112_21_gram374_checked box12112_21_gram379_checked

def box12112_21_gram367 : Tree 12 := .split 3 0x613072636032 2 8 (-93538505663266) box12112_21_gram368 box12112_21_gram373
private theorem box12112_21_gram367_checked : box12112_21_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram366_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram367_run box12112_21_gram367_left_eq box12112_21_gram367_right_eq box12112_21_gram368_checked box12112_21_gram373_checked

private def box12112_21_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram366_right.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_21_gram382_run0 : Option (Grid 12) := box12112_21_gram382_run0Rows.map Grid.ofRows
private theorem box12112_21_gram382_run0_eq : (box12112_21_gram366_right.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_21_gram382_run0 := by decide +kernel

private theorem box12112_21_gram382_run : box12112_21_gram366_right.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_21_gram382_run0 :=
  box12112_21_gram382_run0_eq

private def box12112_21_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram382_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram382_left : Option (Grid 12) := box12112_21_gram382_leftRows.map Grid.ofRows
private theorem box12112_21_gram382_left_eq : splitChild? row12112Orientation.signs box12112_21_gram382_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram382_left := by decide +kernel

private def box12112_21_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram382_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram382_right : Option (Grid 12) := box12112_21_gram382_rightRows.map Grid.ofRows
private theorem box12112_21_gram382_right_eq : splitChild? row12112Orientation.signs box12112_21_gram382_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram382_right := by decide +kernel

private theorem box12112_21_gram383_run : box12112_21_gram382_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram382_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram382_left

private def box12112_21_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram382_left 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram383_left : Option (Grid 12) := box12112_21_gram383_leftRows.map Grid.ofRows
private theorem box12112_21_gram383_left_eq : splitChild? row12112Orientation.signs box12112_21_gram382_left 0 0 2 3 (73100000778758) false = box12112_21_gram383_left := by decide +kernel

private def box12112_21_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram382_left 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram383_right : Option (Grid 12) := box12112_21_gram383_rightRows.map Grid.ofRows
private theorem box12112_21_gram383_right_eq : splitChild? row12112Orientation.signs box12112_21_gram382_left 0 0 2 3 (73100000778758) true = box12112_21_gram383_right := by decide +kernel

private def box12112_21_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram383_left.bind (run row12112Orientation.signs 13 0x9271918281329271817371325132728350635162653261322130))).map Grid.toRows)
private def box12112_21_gram384_run0 : Option (Grid 12) := box12112_21_gram384_run0Rows.map Grid.ofRows
private theorem box12112_21_gram384_run0_eq : (box12112_21_gram383_left.bind (run row12112Orientation.signs 13 0x9271918281329271817371325132728350635162653261322130)) = box12112_21_gram384_run0 := by decide +kernel

private theorem box12112_21_gram384_run : box12112_21_gram383_left.bind (run row12112Orientation.signs 13 0x9271918281329271817371325132728350635162653261322130) = box12112_21_gram384_run0 :=
  box12112_21_gram384_run0_eq

private def box12112_21_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram384_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram384_left : Option (Grid 12) := box12112_21_gram384_leftRows.map Grid.ofRows
private theorem box12112_21_gram384_left_eq : splitChild? row12112Orientation.signs box12112_21_gram384_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram384_left := by decide +kernel

private def box12112_21_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram384_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram384_right : Option (Grid 12) := box12112_21_gram384_rightRows.map Grid.ofRows
private theorem box12112_21_gram384_right_eq : splitChild? row12112Orientation.signs box12112_21_gram384_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram384_right := by decide +kernel

private def box12112_21_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram384_left.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_21_gram385_run0 : Option (Grid 12) := box12112_21_gram385_run0Rows.map Grid.ofRows
private theorem box12112_21_gram385_run0_eq : (box12112_21_gram384_left.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_21_gram385_run0 := by decide +kernel

private theorem box12112_21_gram385_run : box12112_21_gram384_left.bind (run row12112Orientation.signs 2 0x86736532) = box12112_21_gram385_run0 :=
  box12112_21_gram385_run0_eq

private def box12112_21_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram385_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram385_left : Option (Grid 12) := box12112_21_gram385_leftRows.map Grid.ofRows
private theorem box12112_21_gram385_left_eq : splitChild? row12112Orientation.signs box12112_21_gram385_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram385_left := by decide +kernel

private def box12112_21_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram385_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram385_right : Option (Grid 12) := box12112_21_gram385_rightRows.map Grid.ofRows
private theorem box12112_21_gram385_right_eq : splitChild? row12112Orientation.signs box12112_21_gram385_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram385_right := by decide +kernel

private def box12112_21_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram385_left.bind (run row12112Orientation.signs 11 0x82969286928595639562936292717283658253828632))).map Grid.toRows)
private def box12112_21_gram386_run0 : Option (Grid 12) := box12112_21_gram386_run0Rows.map Grid.ofRows
private theorem box12112_21_gram386_run0_eq : (box12112_21_gram385_left.bind (run row12112Orientation.signs 11 0x82969286928595639562936292717283658253828632)) = box12112_21_gram386_run0 := by decide +kernel

private theorem box12112_21_gram386_run : box12112_21_gram385_left.bind (run row12112Orientation.signs 11 0x82969286928595639562936292717283658253828632) = box12112_21_gram386_run0 :=
  box12112_21_gram386_run0_eq

def box12112_21_gram386 : Tree 12 := .close 11 0x82969286928595639562936292717283658253828632
private theorem box12112_21_gram386_checked : box12112_21_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram385_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram386_run (by decide +kernel)

private def box12112_21_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram385_right.bind (run row12112Orientation.signs 19 0x8431842143214296648284914251549695639582918293629286428565825382518286328132))).map Grid.toRows)
private def box12112_21_gram387_run0 : Option (Grid 12) := box12112_21_gram387_run0Rows.map Grid.ofRows
private theorem box12112_21_gram387_run0_eq : (box12112_21_gram385_right.bind (run row12112Orientation.signs 19 0x8431842143214296648284914251549695639582918293629286428565825382518286328132)) = box12112_21_gram387_run0 := by decide +kernel

private theorem box12112_21_gram387_run : box12112_21_gram385_right.bind (run row12112Orientation.signs 19 0x8431842143214296648284914251549695639582918293629286428565825382518286328132) = box12112_21_gram387_run0 :=
  box12112_21_gram387_run0_eq

def box12112_21_gram387 : Tree 12 := .close 19 0x8431842143214296648284914251549695639582918293629286428565825382518286328132
private theorem box12112_21_gram387_checked : box12112_21_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram385_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram387_run (by decide +kernel)

def box12112_21_gram385 : Tree 12 := .split 2 0x86736532 2 8 (-104969822908417) box12112_21_gram386 box12112_21_gram387
private theorem box12112_21_gram385_checked : box12112_21_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram384_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram385_run box12112_21_gram385_left_eq box12112_21_gram385_right_eq box12112_21_gram386_checked box12112_21_gram387_checked

private def box12112_21_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram384_right.bind (run row12112Orientation.signs 5 0x80638632867376326032))).map Grid.toRows)
private def box12112_21_gram388_run0 : Option (Grid 12) := box12112_21_gram388_run0Rows.map Grid.ofRows
private theorem box12112_21_gram388_run0_eq : (box12112_21_gram384_right.bind (run row12112Orientation.signs 5 0x80638632867376326032)) = box12112_21_gram388_run0 := by decide +kernel

private theorem box12112_21_gram388_run : box12112_21_gram384_right.bind (run row12112Orientation.signs 5 0x80638632867376326032) = box12112_21_gram388_run0 :=
  box12112_21_gram388_run0_eq

private def box12112_21_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram388_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram388_left : Option (Grid 12) := box12112_21_gram388_leftRows.map Grid.ofRows
private theorem box12112_21_gram388_left_eq : splitChild? row12112Orientation.signs box12112_21_gram388_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram388_left := by decide +kernel

private def box12112_21_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram388_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram388_right : Option (Grid 12) := box12112_21_gram388_rightRows.map Grid.ofRows
private theorem box12112_21_gram388_right_eq : splitChild? row12112Orientation.signs box12112_21_gram388_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram388_right := by decide +kernel

private def box12112_21_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram388_left.bind (run row12112Orientation.signs 27 0x842184904210429681969286619440818690648084919271907191829052713270329271958692867283658291825082863281328032))).map Grid.toRows)
private def box12112_21_gram389_run0 : Option (Grid 12) := box12112_21_gram389_run0Rows.map Grid.ofRows
private theorem box12112_21_gram389_run0_eq : (box12112_21_gram388_left.bind (run row12112Orientation.signs 27 0x842184904210429681969286619440818690648084919271907191829052713270329271958692867283658291825082863281328032)) = box12112_21_gram389_run0 := by decide +kernel

private theorem box12112_21_gram389_run : box12112_21_gram388_left.bind (run row12112Orientation.signs 27 0x842184904210429681969286619440818690648084919271907191829052713270329271958692867283658291825082863281328032) = box12112_21_gram389_run0 :=
  box12112_21_gram389_run0_eq

def box12112_21_gram389 : Tree 12 := .close 27 0x842184904210429681969286619440818690648084919271907191829052713270329271958692867283658291825082863281328032
private theorem box12112_21_gram389_checked : box12112_21_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram389_run (by decide +kernel)

private def box12112_21_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram388_right.bind (run row12112Orientation.signs 32 0xb3a5a365a6b3b5a3b372a321a3b6a685a285b263b372a352a821a285b563b263b372a821a251a194b2639182b3729286b2767683728365825382518286328132))).map Grid.toRows)
private def box12112_21_gram390_run0 : Option (Grid 12) := box12112_21_gram390_run0Rows.map Grid.ofRows
private theorem box12112_21_gram390_run0_eq : (box12112_21_gram388_right.bind (run row12112Orientation.signs 32 0xb3a5a365a6b3b5a3b372a321a3b6a685a285b263b372a352a821a285b563b263b372a821a251a194b2639182b3729286b2767683728365825382518286328132)) = box12112_21_gram390_run0 := by decide +kernel

private theorem box12112_21_gram390_run : box12112_21_gram388_right.bind (run row12112Orientation.signs 32 0xb3a5a365a6b3b5a3b372a321a3b6a685a285b263b372a352a821a285b563b263b372a821a251a194b2639182b3729286b2767683728365825382518286328132) = box12112_21_gram390_run0 :=
  box12112_21_gram390_run0_eq

def box12112_21_gram390 : Tree 12 := .close 32 0xb3a5a365a6b3b5a3b372a321a3b6a685a285b263b372a352a821a285b563b263b372a821a251a194b2639182b3729286b2767683728365825382518286328132
private theorem box12112_21_gram390_checked : box12112_21_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram390_run (by decide +kernel)

def box12112_21_gram388 : Tree 12 := .split 5 0x80638632867376326032 2 8 (-104969822908417) box12112_21_gram389 box12112_21_gram390
private theorem box12112_21_gram388_checked : box12112_21_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram384_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram388_run box12112_21_gram388_left_eq box12112_21_gram388_right_eq box12112_21_gram389_checked box12112_21_gram390_checked

def box12112_21_gram384 : Tree 12 := .split 13 0x9271918281329271817371325132728350635162653261322130 3 6 (-41322778275606) box12112_21_gram385 box12112_21_gram388
private theorem box12112_21_gram384_checked : box12112_21_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram384_run box12112_21_gram384_left_eq box12112_21_gram384_right_eq box12112_21_gram385_checked box12112_21_gram388_checked

private def box12112_21_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram383_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130))).map Grid.toRows)
private def box12112_21_gram391_run0 : Option (Grid 12) := box12112_21_gram391_run0Rows.map Grid.ofRows
private theorem box12112_21_gram391_run0_eq : (box12112_21_gram383_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130)) = box12112_21_gram391_run0 := by decide +kernel

private theorem box12112_21_gram391_run : box12112_21_gram383_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130) = box12112_21_gram391_run0 :=
  box12112_21_gram391_run0_eq

private def box12112_21_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram391_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram391_left : Option (Grid 12) := box12112_21_gram391_leftRows.map Grid.ofRows
private theorem box12112_21_gram391_left_eq : splitChild? row12112Orientation.signs box12112_21_gram391_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram391_left := by decide +kernel

private def box12112_21_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram391_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram391_right : Option (Grid 12) := box12112_21_gram391_rightRows.map Grid.ofRows
private theorem box12112_21_gram391_right_eq : splitChild? row12112Orientation.signs box12112_21_gram391_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram391_right := by decide +kernel

private def box12112_21_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram391_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532))).map Grid.toRows)
private def box12112_21_gram392_run0 : Option (Grid 12) := box12112_21_gram392_run0Rows.map Grid.ofRows
private theorem box12112_21_gram392_run0_eq : (box12112_21_gram391_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532)) = box12112_21_gram392_run0 := by decide +kernel

private theorem box12112_21_gram392_run : box12112_21_gram391_left.bind (run row12112Orientation.signs 7 0x8296928692858673956286326532) = box12112_21_gram392_run0 :=
  box12112_21_gram392_run0_eq

def box12112_21_gram392 : Tree 12 := .close 7 0x8296928692858673956286326532
private theorem box12112_21_gram392_checked : box12112_21_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram392_run (by decide +kernel)

private theorem box12112_21_gram393_run : box12112_21_gram391_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram391_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram391_right

private def box12112_21_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram391_right 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram393_left : Option (Grid 12) := box12112_21_gram393_leftRows.map Grid.ofRows
private theorem box12112_21_gram393_left_eq : splitChild? row12112Orientation.signs box12112_21_gram391_right 0 0 2 8 (-104969822908417) false = box12112_21_gram393_left := by decide +kernel

private def box12112_21_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram391_right 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram393_right : Option (Grid 12) := box12112_21_gram393_rightRows.map Grid.ofRows
private theorem box12112_21_gram393_right_eq : splitChild? row12112Orientation.signs box12112_21_gram391_right 0 0 2 8 (-104969822908417) true = box12112_21_gram393_right := by decide +kernel

private def box12112_21_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram393_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_21_gram394_run0 : Option (Grid 12) := box12112_21_gram394_run0Rows.map Grid.ofRows
private theorem box12112_21_gram394_run0_eq : (box12112_21_gram393_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_21_gram394_run0 := by decide +kernel

private theorem box12112_21_gram394_run : box12112_21_gram393_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_21_gram394_run0 :=
  box12112_21_gram394_run0_eq

def box12112_21_gram394 : Tree 12 := .close 2 0x82968632
private theorem box12112_21_gram394_checked : box12112_21_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram394_run (by decide +kernel)

private def box12112_21_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram393_right.bind (run row12112Orientation.signs 16 0x9286928586929562863282969286863292719183867393627632653271327283))).map Grid.toRows)
private def box12112_21_gram395_run0 : Option (Grid 12) := box12112_21_gram395_run0Rows.map Grid.ofRows
private theorem box12112_21_gram395_run0_eq : (box12112_21_gram393_right.bind (run row12112Orientation.signs 16 0x9286928586929562863282969286863292719183867393627632653271327283)) = box12112_21_gram395_run0 := by decide +kernel

private theorem box12112_21_gram395_run : box12112_21_gram393_right.bind (run row12112Orientation.signs 16 0x9286928586929562863282969286863292719183867393627632653271327283) = box12112_21_gram395_run0 :=
  box12112_21_gram395_run0_eq

def box12112_21_gram395 : Tree 12 := .close 16 0x9286928586929562863282969286863292719183867393627632653271327283
private theorem box12112_21_gram395_checked : box12112_21_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram395_run (by decide +kernel)

def box12112_21_gram393 : Tree 12 := .split 0 0x0 2 8 (-104969822908417) box12112_21_gram394 box12112_21_gram395
private theorem box12112_21_gram393_checked : box12112_21_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram391_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram393_run box12112_21_gram393_left_eq box12112_21_gram393_right_eq box12112_21_gram394_checked box12112_21_gram395_checked

def box12112_21_gram391 : Tree 12 := .split 7 0x9271918393629271728381322130 3 6 (-41322778275606) box12112_21_gram392 box12112_21_gram393
private theorem box12112_21_gram391_checked : box12112_21_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram391_run box12112_21_gram391_left_eq box12112_21_gram391_right_eq box12112_21_gram392_checked box12112_21_gram393_checked

def box12112_21_gram383 : Tree 12 := .split 0 0x0 2 3 (73100000778758) box12112_21_gram384 box12112_21_gram391
private theorem box12112_21_gram383_checked : box12112_21_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram383_run box12112_21_gram383_left_eq box12112_21_gram383_right_eq box12112_21_gram384_checked box12112_21_gram391_checked

private def box12112_21_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram382_right.bind (run row12112Orientation.signs 2 0x42857283))).map Grid.toRows)
private def box12112_21_gram396_run0 : Option (Grid 12) := box12112_21_gram396_run0Rows.map Grid.ofRows
private theorem box12112_21_gram396_run0_eq : (box12112_21_gram382_right.bind (run row12112Orientation.signs 2 0x42857283)) = box12112_21_gram396_run0 := by decide +kernel

private theorem box12112_21_gram396_run : box12112_21_gram382_right.bind (run row12112Orientation.signs 2 0x42857283) = box12112_21_gram396_run0 :=
  box12112_21_gram396_run0_eq

private def box12112_21_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram396_run0 0 0 2 3 (73100000778758) false).map Grid.toRows)
private def box12112_21_gram396_left : Option (Grid 12) := box12112_21_gram396_leftRows.map Grid.ofRows
private theorem box12112_21_gram396_left_eq : splitChild? row12112Orientation.signs box12112_21_gram396_run0 0 0 2 3 (73100000778758) false = box12112_21_gram396_left := by decide +kernel

private def box12112_21_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram396_run0 0 0 2 3 (73100000778758) true).map Grid.toRows)
private def box12112_21_gram396_right : Option (Grid 12) := box12112_21_gram396_rightRows.map Grid.ofRows
private theorem box12112_21_gram396_right_eq : splitChild? row12112Orientation.signs box12112_21_gram396_run0 0 0 2 3 (73100000778758) true = box12112_21_gram396_right := by decide +kernel

private def box12112_21_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram396_left.bind (run row12112Orientation.signs 16 0x5182421092837283516353829362b16251628652653281326132513292712130))).map Grid.toRows)
private def box12112_21_gram397_run0 : Option (Grid 12) := box12112_21_gram397_run0Rows.map Grid.ofRows
private theorem box12112_21_gram397_run0_eq : (box12112_21_gram396_left.bind (run row12112Orientation.signs 16 0x5182421092837283516353829362b16251628652653281326132513292712130)) = box12112_21_gram397_run0 := by decide +kernel

private theorem box12112_21_gram397_run : box12112_21_gram396_left.bind (run row12112Orientation.signs 16 0x5182421092837283516353829362b16251628652653281326132513292712130) = box12112_21_gram397_run0 :=
  box12112_21_gram397_run0_eq

private def box12112_21_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram397_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram397_left : Option (Grid 12) := box12112_21_gram397_leftRows.map Grid.ofRows
private theorem box12112_21_gram397_left_eq : splitChild? row12112Orientation.signs box12112_21_gram397_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram397_left := by decide +kernel

private def box12112_21_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram397_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram397_right : Option (Grid 12) := box12112_21_gram397_rightRows.map Grid.ofRows
private theorem box12112_21_gram397_right_eq : splitChild? row12112Orientation.signs box12112_21_gram397_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram397_right := by decide +kernel

private def box12112_21_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram397_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_21_gram398_run0 : Option (Grid 12) := box12112_21_gram398_run0Rows.map Grid.ofRows
private theorem box12112_21_gram398_run0_eq : (box12112_21_gram397_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_21_gram398_run0 := by decide +kernel

private theorem box12112_21_gram398_run : box12112_21_gram397_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_21_gram398_run0 :=
  box12112_21_gram398_run0_eq

private def box12112_21_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram398_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram398_left : Option (Grid 12) := box12112_21_gram398_leftRows.map Grid.ofRows
private theorem box12112_21_gram398_left_eq : splitChild? row12112Orientation.signs box12112_21_gram398_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram398_left := by decide +kernel

private def box12112_21_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram398_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram398_right : Option (Grid 12) := box12112_21_gram398_rightRows.map Grid.ofRows
private theorem box12112_21_gram398_right_eq : splitChild? row12112Orientation.signs box12112_21_gram398_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram398_right := by decide +kernel

private def box12112_21_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram398_left.bind (run row12112Orientation.signs 17 0x63426432428184618641843143216480431042104081849191829286863281328032))).map Grid.toRows)
private def box12112_21_gram399_run0 : Option (Grid 12) := box12112_21_gram399_run0Rows.map Grid.ofRows
private theorem box12112_21_gram399_run0_eq : (box12112_21_gram398_left.bind (run row12112Orientation.signs 17 0x63426432428184618641843143216480431042104081849191829286863281328032)) = box12112_21_gram399_run0 := by decide +kernel

private theorem box12112_21_gram399_run : box12112_21_gram398_left.bind (run row12112Orientation.signs 17 0x63426432428184618641843143216480431042104081849191829286863281328032) = box12112_21_gram399_run0 :=
  box12112_21_gram399_run0_eq

def box12112_21_gram399 : Tree 12 := .close 17 0x63426432428184618641843143216480431042104081849191829286863281328032
private theorem box12112_21_gram399_checked : box12112_21_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram398_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram399_run (by decide +kernel)

private def box12112_21_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram398_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132))).map Grid.toRows)
private def box12112_21_gram400_run0 : Option (Grid 12) := box12112_21_gram400_run0Rows.map Grid.ofRows
private theorem box12112_21_gram400_run0_eq : (box12112_21_gram398_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132)) = box12112_21_gram400_run0 := by decide +kernel

private theorem box12112_21_gram400_run : box12112_21_gram398_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132) = box12112_21_gram400_run0 :=
  box12112_21_gram400_run0_eq

def box12112_21_gram400 : Tree 12 := .close 17 0x61949184645354824381425184215496428595639582658253829182518286328132
private theorem box12112_21_gram400_checked : box12112_21_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram400_run (by decide +kernel)

def box12112_21_gram398 : Tree 12 := .split 1 0x6132 2 8 (-82107188418115) box12112_21_gram399 box12112_21_gram400
private theorem box12112_21_gram398_checked : box12112_21_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram398_run box12112_21_gram398_left_eq box12112_21_gram398_right_eq box12112_21_gram399_checked box12112_21_gram400_checked

private def box12112_21_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram397_right.bind (run row12112Orientation.signs 32 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387928676b3b8738673b832b38776b3b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132))).map Grid.toRows)
private def box12112_21_gram401_run0 : Option (Grid 12) := box12112_21_gram401_run0Rows.map Grid.ofRows
private theorem box12112_21_gram401_run0_eq : (box12112_21_gram397_right.bind (run row12112Orientation.signs 32 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387928676b3b8738673b832b38776b3b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132)) = box12112_21_gram401_run0 := by decide +kernel

private def box12112_21_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram401_run0.bind (run row12112Orientation.signs 30 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387))).map Grid.toRows)
private def box12112_21_gram401_run32 : Option (Grid 12) := box12112_21_gram401_run32Rows.map Grid.ofRows
private theorem box12112_21_gram401_run32_eq : (box12112_21_gram401_run0.bind (run row12112Orientation.signs 30 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387)) = box12112_21_gram401_run32 := by decide +kernel

private theorem box12112_21_gram401_run : box12112_21_gram397_right.bind (run row12112Orientation.signs 62 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387928676b3b8738673b832b38776b3b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132) = box12112_21_gram401_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387928676b3b8738673b832b38776b3b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132 box12112_21_gram401_run0_eq (box12112_21_gram401_run32_eq)

def box12112_21_gram401 : Tree 12 := .close 62 0xb1a5a194a9829182b532a82151ba53869286b1a5a1948673a1829182b532b132a251b38753869286a8b5a19476b3b8738673b563b26381639182b387928676b3b8738673b832b38776b3b873b863b263b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132
private theorem box12112_21_gram401_checked : box12112_21_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram397_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram401_run (by decide +kernel)

def box12112_21_gram397 : Tree 12 := .split 16 0x5182421092837283516353829362b16251628652653281326132513292712130 3 6 (-41322778275606) box12112_21_gram398 box12112_21_gram401
private theorem box12112_21_gram397_checked : box12112_21_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram396_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram397_run box12112_21_gram397_left_eq box12112_21_gram397_right_eq box12112_21_gram398_checked box12112_21_gram401_checked

private def box12112_21_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram396_right.bind (run row12112Orientation.signs 9 0x703251204210728386735063653251322130))).map Grid.toRows)
private def box12112_21_gram402_run0 : Option (Grid 12) := box12112_21_gram402_run0Rows.map Grid.ofRows
private theorem box12112_21_gram402_run0_eq : (box12112_21_gram396_right.bind (run row12112Orientation.signs 9 0x703251204210728386735063653251322130)) = box12112_21_gram402_run0 := by decide +kernel

private theorem box12112_21_gram402_run : box12112_21_gram396_right.bind (run row12112Orientation.signs 9 0x703251204210728386735063653251322130) = box12112_21_gram402_run0 :=
  box12112_21_gram402_run0_eq

private def box12112_21_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram402_run0 0 0 3 6 (-41322778275606) false).map Grid.toRows)
private def box12112_21_gram402_left : Option (Grid 12) := box12112_21_gram402_leftRows.map Grid.ofRows
private theorem box12112_21_gram402_left_eq : splitChild? row12112Orientation.signs box12112_21_gram402_run0 0 0 3 6 (-41322778275606) false = box12112_21_gram402_left := by decide +kernel

private def box12112_21_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram402_run0 0 0 3 6 (-41322778275606) true).map Grid.toRows)
private def box12112_21_gram402_right : Option (Grid 12) := box12112_21_gram402_rightRows.map Grid.ofRows
private theorem box12112_21_gram402_right_eq : splitChild? row12112Orientation.signs box12112_21_gram402_run0 0 0 3 6 (-41322778275606) true = box12112_21_gram402_right := by decide +kernel

private def box12112_21_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram402_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_21_gram403_run0 : Option (Grid 12) := box12112_21_gram403_run0Rows.map Grid.ofRows
private theorem box12112_21_gram403_run0_eq : (box12112_21_gram402_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_21_gram403_run0 := by decide +kernel

private theorem box12112_21_gram403_run : box12112_21_gram402_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_21_gram403_run0 :=
  box12112_21_gram403_run0_eq

private def box12112_21_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram403_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram403_left : Option (Grid 12) := box12112_21_gram403_leftRows.map Grid.ofRows
private theorem box12112_21_gram403_left_eq : splitChild? row12112Orientation.signs box12112_21_gram403_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram403_left := by decide +kernel

private def box12112_21_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram403_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram403_right : Option (Grid 12) := box12112_21_gram403_rightRows.map Grid.ofRows
private theorem box12112_21_gram403_right_eq : splitChild? row12112Orientation.signs box12112_21_gram403_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram403_right := by decide +kernel

private def box12112_21_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram403_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_21_gram404_run0 : Option (Grid 12) := box12112_21_gram404_run0Rows.map Grid.ofRows
private theorem box12112_21_gram404_run0_eq : (box12112_21_gram403_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132)) = box12112_21_gram404_run0 := by decide +kernel

private theorem box12112_21_gram404_run : box12112_21_gram403_left.bind (run row12112Orientation.signs 13 0x6321619881968692918292716198928672837183918286328132) = box12112_21_gram404_run0 :=
  box12112_21_gram404_run0_eq

def box12112_21_gram404 : Tree 12 := .close 13 0x6321619881968692918292716198928672837183918286328132
private theorem box12112_21_gram404_checked : box12112_21_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram404_run (by decide +kernel)

private def box12112_21_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram403_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_21_gram405_run0 : Option (Grid 12) := box12112_21_gram405_run0Rows.map Grid.ofRows
private theorem box12112_21_gram405_run0_eq : (box12112_21_gram403_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_21_gram405_run0 := by decide +kernel

private theorem box12112_21_gram405_run : box12112_21_gram403_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_21_gram405_run0 :=
  box12112_21_gram405_run0_eq

def box12112_21_gram405 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_21_gram405_checked : box12112_21_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram405_run (by decide +kernel)

def box12112_21_gram403 : Tree 12 := .split 1 0x6132 2 8 (-82107188418115) box12112_21_gram404 box12112_21_gram405
private theorem box12112_21_gram403_checked : box12112_21_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram402_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram403_run box12112_21_gram403_left_eq box12112_21_gram403_right_eq box12112_21_gram404_checked box12112_21_gram405_checked

private def box12112_21_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram402_right.bind (run row12112Orientation.signs 4 0x9271865265326032))).map Grid.toRows)
private def box12112_21_gram406_run0 : Option (Grid 12) := box12112_21_gram406_run0Rows.map Grid.ofRows
private theorem box12112_21_gram406_run0_eq : (box12112_21_gram402_right.bind (run row12112Orientation.signs 4 0x9271865265326032)) = box12112_21_gram406_run0 := by decide +kernel

private theorem box12112_21_gram406_run : box12112_21_gram402_right.bind (run row12112Orientation.signs 4 0x9271865265326032) = box12112_21_gram406_run0 :=
  box12112_21_gram406_run0_eq

private def box12112_21_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram406_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram406_left : Option (Grid 12) := box12112_21_gram406_leftRows.map Grid.ofRows
private theorem box12112_21_gram406_left_eq : splitChild? row12112Orientation.signs box12112_21_gram406_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram406_left := by decide +kernel

private def box12112_21_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram406_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram406_right : Option (Grid 12) := box12112_21_gram406_rightRows.map Grid.ofRows
private theorem box12112_21_gram406_right_eq : splitChild? row12112Orientation.signs box12112_21_gram406_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram406_right := by decide +kernel

private def box12112_21_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram406_left.bind (run row12112Orientation.signs 27 0x842142969286648384914391927142518690549691829082956293629062927190719021928672837183658291825182863281328032))).map Grid.toRows)
private def box12112_21_gram407_run0 : Option (Grid 12) := box12112_21_gram407_run0Rows.map Grid.ofRows
private theorem box12112_21_gram407_run0_eq : (box12112_21_gram406_left.bind (run row12112Orientation.signs 27 0x842142969286648384914391927142518690549691829082956293629062927190719021928672837183658291825182863281328032)) = box12112_21_gram407_run0 := by decide +kernel

private theorem box12112_21_gram407_run : box12112_21_gram406_left.bind (run row12112Orientation.signs 27 0x842142969286648384914391927142518690549691829082956293629062927190719021928672837183658291825182863281328032) = box12112_21_gram407_run0 :=
  box12112_21_gram407_run0_eq

def box12112_21_gram407 : Tree 12 := .close 27 0x842142969286648384914391927142518690549691829082956293629062927190719021928672837183658291825182863281328032
private theorem box12112_21_gram407_checked : box12112_21_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram407_run (by decide +kernel)

private def box12112_21_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram406_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_21_gram408_run0 : Option (Grid 12) := box12112_21_gram408_run0Rows.map Grid.ofRows
private theorem box12112_21_gram408_run0_eq : (box12112_21_gram406_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_21_gram408_run0 := by decide +kernel

private theorem box12112_21_gram408_run : box12112_21_gram406_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_21_gram408_run0 :=
  box12112_21_gram408_run0_eq

def box12112_21_gram408 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_21_gram408_checked : box12112_21_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram408_run (by decide +kernel)

def box12112_21_gram406 : Tree 12 := .split 4 0x9271865265326032 2 8 (-82107188418115) box12112_21_gram407 box12112_21_gram408
private theorem box12112_21_gram406_checked : box12112_21_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram402_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram406_run box12112_21_gram406_left_eq box12112_21_gram406_right_eq box12112_21_gram407_checked box12112_21_gram408_checked

def box12112_21_gram402 : Tree 12 := .split 9 0x703251204210728386735063653251322130 3 6 (-41322778275606) box12112_21_gram403 box12112_21_gram406
private theorem box12112_21_gram402_checked : box12112_21_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram396_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram402_run box12112_21_gram402_left_eq box12112_21_gram402_right_eq box12112_21_gram403_checked box12112_21_gram406_checked

def box12112_21_gram396 : Tree 12 := .split 2 0x42857283 2 3 (73100000778758) box12112_21_gram397 box12112_21_gram402
private theorem box12112_21_gram396_checked : box12112_21_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram396_run box12112_21_gram396_left_eq box12112_21_gram396_right_eq box12112_21_gram397_checked box12112_21_gram402_checked

def box12112_21_gram382 : Tree 12 := .split 3 0x613072636032 2 8 (-93538505663266) box12112_21_gram383 box12112_21_gram396
private theorem box12112_21_gram382_checked : box12112_21_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram382_run box12112_21_gram382_left_eq box12112_21_gram382_right_eq box12112_21_gram383_checked box12112_21_gram396_checked

def box12112_21_gram366 : Tree 12 := .split 0 0x0 3 6 (-53188228579910) box12112_21_gram367 box12112_21_gram382
theorem box12112_21_gram366_checked : box12112_21_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram366_run box12112_21_gram366_left_eq box12112_21_gram366_right_eq box12112_21_gram367_checked box12112_21_gram382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
