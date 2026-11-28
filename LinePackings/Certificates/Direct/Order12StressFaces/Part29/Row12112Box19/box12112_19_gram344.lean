module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_19_gram344_run : box12112_19_gram320_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram320_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram320_right

private def box12112_19_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram320_right 0 0 3 6 (-54195792629854) false).map Grid.toRows)
private def box12112_19_gram344_left : Option (Grid 12) := box12112_19_gram344_leftRows.map Grid.ofRows
private theorem box12112_19_gram344_left_eq : splitChild? row12112Orientation.signs box12112_19_gram320_right 0 0 3 6 (-54195792629854) false = box12112_19_gram344_left := by decide +kernel

private def box12112_19_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram320_right 0 0 3 6 (-54195792629854) true).map Grid.toRows)
private def box12112_19_gram344_right : Option (Grid 12) := box12112_19_gram344_rightRows.map Grid.ofRows
private theorem box12112_19_gram344_right_eq : splitChild? row12112Orientation.signs box12112_19_gram320_right 0 0 3 6 (-54195792629854) true = box12112_19_gram344_right := by decide +kernel

private def box12112_19_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram344_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_19_gram345_run0 : Option (Grid 12) := box12112_19_gram345_run0Rows.map Grid.ofRows
private theorem box12112_19_gram345_run0_eq : (box12112_19_gram344_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_19_gram345_run0 := by decide +kernel

private theorem box12112_19_gram345_run : box12112_19_gram344_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_19_gram345_run0 :=
  box12112_19_gram345_run0_eq

private def box12112_19_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram345_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram345_left : Option (Grid 12) := box12112_19_gram345_leftRows.map Grid.ofRows
private theorem box12112_19_gram345_left_eq : splitChild? row12112Orientation.signs box12112_19_gram345_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram345_left := by decide +kernel

private def box12112_19_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram345_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram345_right : Option (Grid 12) := box12112_19_gram345_rightRows.map Grid.ofRows
private theorem box12112_19_gram345_right_eq : splitChild? row12112Orientation.signs box12112_19_gram345_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram345_right := by decide +kernel

private def box12112_19_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram345_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_19_gram346_run0 : Option (Grid 12) := box12112_19_gram346_run0Rows.map Grid.ofRows
private theorem box12112_19_gram346_run0_eq : (box12112_19_gram345_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_19_gram346_run0 := by decide +kernel

private theorem box12112_19_gram346_run : box12112_19_gram345_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_19_gram346_run0 :=
  box12112_19_gram346_run0_eq

private def box12112_19_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram346_run0 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram346_left : Option (Grid 12) := box12112_19_gram346_leftRows.map Grid.ofRows
private theorem box12112_19_gram346_left_eq : splitChild? row12112Orientation.signs box12112_19_gram346_run0 0 0 2 3 (72214868634466) false = box12112_19_gram346_left := by decide +kernel

private def box12112_19_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram346_run0 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram346_right : Option (Grid 12) := box12112_19_gram346_rightRows.map Grid.ofRows
private theorem box12112_19_gram346_right_eq : splitChild? row12112Orientation.signs box12112_19_gram346_run0 0 0 2 3 (72214868634466) true = box12112_19_gram346_right := by decide +kernel

private def box12112_19_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram346_left.bind (run row12112Orientation.signs 14 0x95629271918281328152713251329271728353825162653261322130))).map Grid.toRows)
private def box12112_19_gram347_run0 : Option (Grid 12) := box12112_19_gram347_run0Rows.map Grid.ofRows
private theorem box12112_19_gram347_run0_eq : (box12112_19_gram346_left.bind (run row12112Orientation.signs 14 0x95629271918281328152713251329271728353825162653261322130)) = box12112_19_gram347_run0 := by decide +kernel

private theorem box12112_19_gram347_run : box12112_19_gram346_left.bind (run row12112Orientation.signs 14 0x95629271918281328152713251329271728353825162653261322130) = box12112_19_gram347_run0 :=
  box12112_19_gram347_run0_eq

private def box12112_19_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram347_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram347_left : Option (Grid 12) := box12112_19_gram347_leftRows.map Grid.ofRows
private theorem box12112_19_gram347_left_eq : splitChild? row12112Orientation.signs box12112_19_gram347_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram347_left := by decide +kernel

private def box12112_19_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram347_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram347_right : Option (Grid 12) := box12112_19_gram347_rightRows.map Grid.ofRows
private theorem box12112_19_gram347_right_eq : splitChild? row12112Orientation.signs box12112_19_gram347_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram347_right := by decide +kernel

private def box12112_19_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram347_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_19_gram348_run0 : Option (Grid 12) := box12112_19_gram348_run0Rows.map Grid.ofRows
private theorem box12112_19_gram348_run0_eq : (box12112_19_gram347_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_19_gram348_run0 := by decide +kernel

private theorem box12112_19_gram348_run : box12112_19_gram347_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_19_gram348_run0 :=
  box12112_19_gram348_run0_eq

def box12112_19_gram348 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_19_gram348_checked : box12112_19_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram347_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram348_run (by decide +kernel)

private def box12112_19_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram347_right.bind (run row12112Orientation.signs 16 0x9276926576837283958265829562865286326598829692858673956393626532))).map Grid.toRows)
private def box12112_19_gram349_run0 : Option (Grid 12) := box12112_19_gram349_run0Rows.map Grid.ofRows
private theorem box12112_19_gram349_run0_eq : (box12112_19_gram347_right.bind (run row12112Orientation.signs 16 0x9276926576837283958265829562865286326598829692858673956393626532)) = box12112_19_gram349_run0 := by decide +kernel

private theorem box12112_19_gram349_run : box12112_19_gram347_right.bind (run row12112Orientation.signs 16 0x9276926576837283958265829562865286326598829692858673956393626532) = box12112_19_gram349_run0 :=
  box12112_19_gram349_run0_eq

def box12112_19_gram349 : Tree 12 := .close 16 0x9276926576837283958265829562865286326598829692858673956393626532
private theorem box12112_19_gram349_checked : box12112_19_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram347_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram349_run (by decide +kernel)

def box12112_19_gram347 : Tree 12 := .split 14 0x95629271918281328152713251329271728353825162653261322130 3 6 (-66090248758840) box12112_19_gram348 box12112_19_gram349
private theorem box12112_19_gram347_checked : box12112_19_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram346_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram347_run box12112_19_gram347_left_eq box12112_19_gram347_right_eq box12112_19_gram348_checked box12112_19_gram349_checked

private def box12112_19_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram346_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_19_gram350_run0 : Option (Grid 12) := box12112_19_gram350_run0Rows.map Grid.ofRows
private theorem box12112_19_gram350_run0_eq : (box12112_19_gram346_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_19_gram350_run0 := by decide +kernel

private theorem box12112_19_gram350_run : box12112_19_gram346_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_19_gram350_run0 :=
  box12112_19_gram350_run0_eq

def box12112_19_gram350 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_19_gram350_checked : box12112_19_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram350_run (by decide +kernel)

def box12112_19_gram346 : Tree 12 := .split 2 0x72838632 2 3 (72214868634466) box12112_19_gram347 box12112_19_gram350
private theorem box12112_19_gram346_checked : box12112_19_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram346_run box12112_19_gram346_left_eq box12112_19_gram346_right_eq box12112_19_gram347_checked box12112_19_gram350_checked

private def box12112_19_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram345_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_19_gram351_run0 : Option (Grid 12) := box12112_19_gram351_run0Rows.map Grid.ofRows
private theorem box12112_19_gram351_run0_eq : (box12112_19_gram345_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_19_gram351_run0 := by decide +kernel

private theorem box12112_19_gram351_run : box12112_19_gram345_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_19_gram351_run0 :=
  box12112_19_gram351_run0_eq

private def box12112_19_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram351_run0 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram351_left : Option (Grid 12) := box12112_19_gram351_leftRows.map Grid.ofRows
private theorem box12112_19_gram351_left_eq : splitChild? row12112Orientation.signs box12112_19_gram351_run0 0 0 2 3 (72214868634466) false = box12112_19_gram351_left := by decide +kernel

private def box12112_19_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram351_run0 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram351_right : Option (Grid 12) := box12112_19_gram351_rightRows.map Grid.ofRows
private theorem box12112_19_gram351_right_eq : splitChild? row12112Orientation.signs box12112_19_gram351_run0 0 0 2 3 (72214868634466) true = box12112_19_gram351_right := by decide +kernel

private def box12112_19_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram351_left.bind (run row12112Orientation.signs 15 0x956292839362928351829362516353825162865265328132613292712130))).map Grid.toRows)
private def box12112_19_gram352_run0 : Option (Grid 12) := box12112_19_gram352_run0Rows.map Grid.ofRows
private theorem box12112_19_gram352_run0_eq : (box12112_19_gram351_left.bind (run row12112Orientation.signs 15 0x956292839362928351829362516353825162865265328132613292712130)) = box12112_19_gram352_run0 := by decide +kernel

private theorem box12112_19_gram352_run : box12112_19_gram351_left.bind (run row12112Orientation.signs 15 0x956292839362928351829362516353825162865265328132613292712130) = box12112_19_gram352_run0 :=
  box12112_19_gram352_run0_eq

private def box12112_19_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram352_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram352_left : Option (Grid 12) := box12112_19_gram352_leftRows.map Grid.ofRows
private theorem box12112_19_gram352_left_eq : splitChild? row12112Orientation.signs box12112_19_gram352_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram352_left := by decide +kernel

private def box12112_19_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram352_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram352_right : Option (Grid 12) := box12112_19_gram352_rightRows.map Grid.ofRows
private theorem box12112_19_gram352_right_eq : splitChild? row12112Orientation.signs box12112_19_gram352_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram352_right := by decide +kernel

private def box12112_19_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram352_left.bind (run row12112Orientation.signs 32 0x928692767683728386928652659882969286928595638692958293626532659853989286956386929582659853989286956386929582936292869263936286326532))).map Grid.toRows)
private def box12112_19_gram353_run0 : Option (Grid 12) := box12112_19_gram353_run0Rows.map Grid.ofRows
private theorem box12112_19_gram353_run0_eq : (box12112_19_gram352_left.bind (run row12112Orientation.signs 32 0x928692767683728386928652659882969286928595638692958293626532659853989286956386929582659853989286956386929582936292869263936286326532)) = box12112_19_gram353_run0 := by decide +kernel

private def box12112_19_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram353_run0.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_19_gram353_run32 : Option (Grid 12) := box12112_19_gram353_run32Rows.map Grid.ofRows
private theorem box12112_19_gram353_run32_eq : (box12112_19_gram353_run0.bind (run row12112Orientation.signs 1 0x9286)) = box12112_19_gram353_run32 := by decide +kernel

private theorem box12112_19_gram353_run : box12112_19_gram352_left.bind (run row12112Orientation.signs 33 0x928692767683728386928652659882969286928595638692958293626532659853989286956386929582659853989286956386929582936292869263936286326532) = box12112_19_gram353_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x928692767683728386928652659882969286928595638692958293626532659853989286956386929582659853989286956386929582936292869263936286326532 box12112_19_gram353_run0_eq (box12112_19_gram353_run32_eq)

def box12112_19_gram353 : Tree 12 := .close 33 0x928692767683728386928652659882969286928595638692958293626532659853989286956386929582659853989286956386929582936292869263936286326532
private theorem box12112_19_gram353_checked : box12112_19_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram353_run (by decide +kernel)

private def box12112_19_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram352_right.bind (run row12112Orientation.signs 7 0x4251549695639362926393626532))).map Grid.toRows)
private def box12112_19_gram354_run0 : Option (Grid 12) := box12112_19_gram354_run0Rows.map Grid.ofRows
private theorem box12112_19_gram354_run0_eq : (box12112_19_gram352_right.bind (run row12112Orientation.signs 7 0x4251549695639362926393626532)) = box12112_19_gram354_run0 := by decide +kernel

private theorem box12112_19_gram354_run : box12112_19_gram352_right.bind (run row12112Orientation.signs 7 0x4251549695639362926393626532) = box12112_19_gram354_run0 :=
  box12112_19_gram354_run0_eq

private def box12112_19_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram354_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram354_left : Option (Grid 12) := box12112_19_gram354_leftRows.map Grid.ofRows
private theorem box12112_19_gram354_left_eq : splitChild? row12112Orientation.signs box12112_19_gram354_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram354_left := by decide +kernel

private def box12112_19_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram354_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram354_right : Option (Grid 12) := box12112_19_gram354_rightRows.map Grid.ofRows
private theorem box12112_19_gram354_right_eq : splitChild? row12112Orientation.signs box12112_19_gram354_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram354_right := by decide +kernel

private def box12112_19_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram354_left.bind (run row12112Orientation.signs 16 0x9862865265988296928595638692958293626598958692869563658253828632))).map Grid.toRows)
private def box12112_19_gram355_run0 : Option (Grid 12) := box12112_19_gram355_run0Rows.map Grid.ofRows
private theorem box12112_19_gram355_run0_eq : (box12112_19_gram354_left.bind (run row12112Orientation.signs 16 0x9862865265988296928595638692958293626598958692869563658253828632)) = box12112_19_gram355_run0 := by decide +kernel

private theorem box12112_19_gram355_run : box12112_19_gram354_left.bind (run row12112Orientation.signs 16 0x9862865265988296928595638692958293626598958692869563658253828632) = box12112_19_gram355_run0 :=
  box12112_19_gram355_run0_eq

def box12112_19_gram355 : Tree 12 := .close 16 0x9862865265988296928595638692958293626598958692869563658253828632
private theorem box12112_19_gram355_checked : box12112_19_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram355_run (by decide +kernel)

private def box12112_19_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram354_right.bind (run row12112Orientation.signs 15 0x619491846453548291824381425184215496428595636582538286328132))).map Grid.toRows)
private def box12112_19_gram356_run0 : Option (Grid 12) := box12112_19_gram356_run0Rows.map Grid.ofRows
private theorem box12112_19_gram356_run0_eq : (box12112_19_gram354_right.bind (run row12112Orientation.signs 15 0x619491846453548291824381425184215496428595636582538286328132)) = box12112_19_gram356_run0 := by decide +kernel

private theorem box12112_19_gram356_run : box12112_19_gram354_right.bind (run row12112Orientation.signs 15 0x619491846453548291824381425184215496428595636582538286328132) = box12112_19_gram356_run0 :=
  box12112_19_gram356_run0_eq

def box12112_19_gram356 : Tree 12 := .close 15 0x619491846453548291824381425184215496428595636582538286328132
private theorem box12112_19_gram356_checked : box12112_19_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram356_run (by decide +kernel)

def box12112_19_gram354 : Tree 12 := .split 7 0x4251549695639362926393626532 2 8 (-81242858479229) box12112_19_gram355 box12112_19_gram356
private theorem box12112_19_gram354_checked : box12112_19_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram354_run box12112_19_gram354_left_eq box12112_19_gram354_right_eq box12112_19_gram355_checked box12112_19_gram356_checked

def box12112_19_gram352 : Tree 12 := .split 15 0x956292839362928351829362516353825162865265328132613292712130 3 6 (-66090248758840) box12112_19_gram353 box12112_19_gram354
private theorem box12112_19_gram352_checked : box12112_19_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram352_run box12112_19_gram352_left_eq box12112_19_gram352_right_eq box12112_19_gram353_checked box12112_19_gram354_checked

private def box12112_19_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram351_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130))).map Grid.toRows)
private def box12112_19_gram357_run0 : Option (Grid 12) := box12112_19_gram357_run0Rows.map Grid.ofRows
private theorem box12112_19_gram357_run0_eq : (box12112_19_gram351_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130)) = box12112_19_gram357_run0 := by decide +kernel

private theorem box12112_19_gram357_run : box12112_19_gram351_right.bind (run row12112Orientation.signs 8 0x95629271728371835382653281322130) = box12112_19_gram357_run0 :=
  box12112_19_gram357_run0_eq

private def box12112_19_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram357_run0 0 0 3 6 (-66090248758840) false).map Grid.toRows)
private def box12112_19_gram357_left : Option (Grid 12) := box12112_19_gram357_leftRows.map Grid.ofRows
private theorem box12112_19_gram357_left_eq : splitChild? row12112Orientation.signs box12112_19_gram357_run0 0 0 3 6 (-66090248758840) false = box12112_19_gram357_left := by decide +kernel

private def box12112_19_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram357_run0 0 0 3 6 (-66090248758840) true).map Grid.toRows)
private def box12112_19_gram357_right : Option (Grid 12) := box12112_19_gram357_rightRows.map Grid.ofRows
private theorem box12112_19_gram357_right_eq : splitChild? row12112Orientation.signs box12112_19_gram357_run0 0 0 3 6 (-66090248758840) true = box12112_19_gram357_right := by decide +kernel

private def box12112_19_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram357_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532))).map Grid.toRows)
private def box12112_19_gram358_run0 : Option (Grid 12) := box12112_19_gram358_run0Rows.map Grid.ofRows
private theorem box12112_19_gram358_run0_eq : (box12112_19_gram357_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532)) = box12112_19_gram358_run0 := by decide +kernel

private theorem box12112_19_gram358_run : box12112_19_gram357_left.bind (run row12112Orientation.signs 6 0x829692859563956286326532) = box12112_19_gram358_run0 :=
  box12112_19_gram358_run0_eq

def box12112_19_gram358 : Tree 12 := .close 6 0x829692859563956286326532
private theorem box12112_19_gram358_checked : box12112_19_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram358_run (by decide +kernel)

private def box12112_19_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram357_right.bind (run row12112Orientation.signs 16 0x8296928595639582865265985398829692859563958293629286863286736532))).map Grid.toRows)
private def box12112_19_gram359_run0 : Option (Grid 12) := box12112_19_gram359_run0Rows.map Grid.ofRows
private theorem box12112_19_gram359_run0_eq : (box12112_19_gram357_right.bind (run row12112Orientation.signs 16 0x8296928595639582865265985398829692859563958293629286863286736532)) = box12112_19_gram359_run0 := by decide +kernel

private theorem box12112_19_gram359_run : box12112_19_gram357_right.bind (run row12112Orientation.signs 16 0x8296928595639582865265985398829692859563958293629286863286736532) = box12112_19_gram359_run0 :=
  box12112_19_gram359_run0_eq

def box12112_19_gram359 : Tree 12 := .close 16 0x8296928595639582865265985398829692859563958293629286863286736532
private theorem box12112_19_gram359_checked : box12112_19_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram359_run (by decide +kernel)

def box12112_19_gram357 : Tree 12 := .split 8 0x95629271728371835382653281322130 3 6 (-66090248758840) box12112_19_gram358 box12112_19_gram359
private theorem box12112_19_gram357_checked : box12112_19_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram357_run box12112_19_gram357_left_eq box12112_19_gram357_right_eq box12112_19_gram358_checked box12112_19_gram359_checked

def box12112_19_gram351 : Tree 12 := .split 1 0x7283 2 3 (72214868634466) box12112_19_gram352 box12112_19_gram357
private theorem box12112_19_gram351_checked : box12112_19_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram351_run box12112_19_gram351_left_eq box12112_19_gram351_right_eq box12112_19_gram352_checked box12112_19_gram357_checked

def box12112_19_gram345 : Tree 12 := .split 3 0x613072636032 2 8 (-92719166090921) box12112_19_gram346 box12112_19_gram351
private theorem box12112_19_gram345_checked : box12112_19_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram344_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram345_run box12112_19_gram345_left_eq box12112_19_gram345_right_eq box12112_19_gram346_checked box12112_19_gram351_checked

private def box12112_19_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram344_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032))).map Grid.toRows)
private def box12112_19_gram360_run0 : Option (Grid 12) := box12112_19_gram360_run0Rows.map Grid.ofRows
private theorem box12112_19_gram360_run0_eq : (box12112_19_gram344_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032)) = box12112_19_gram360_run0 := by decide +kernel

private theorem box12112_19_gram360_run : box12112_19_gram344_right.bind (run row12112Orientation.signs 6 0x613051207263506365326032) = box12112_19_gram360_run0 :=
  box12112_19_gram360_run0_eq

private def box12112_19_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram360_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram360_left : Option (Grid 12) := box12112_19_gram360_leftRows.map Grid.ofRows
private theorem box12112_19_gram360_left_eq : splitChild? row12112Orientation.signs box12112_19_gram360_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram360_left := by decide +kernel

private def box12112_19_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram360_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram360_right : Option (Grid 12) := box12112_19_gram360_rightRows.map Grid.ofRows
private theorem box12112_19_gram360_right_eq : splitChild? row12112Orientation.signs box12112_19_gram360_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram360_right := by decide +kernel

private theorem box12112_19_gram361_run : box12112_19_gram360_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram360_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram360_left

private def box12112_19_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram360_left 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram361_left : Option (Grid 12) := box12112_19_gram361_leftRows.map Grid.ofRows
private theorem box12112_19_gram361_left_eq : splitChild? row12112Orientation.signs box12112_19_gram360_left 0 0 2 3 (72214868634466) false = box12112_19_gram361_left := by decide +kernel

private def box12112_19_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram360_left 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram361_right : Option (Grid 12) := box12112_19_gram361_rightRows.map Grid.ofRows
private theorem box12112_19_gram361_right_eq : splitChild? row12112Orientation.signs box12112_19_gram360_left 0 0 2 3 (72214868634466) true = box12112_19_gram361_right := by decide +kernel

private def box12112_19_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram361_left.bind (run row12112Orientation.signs 10 0x9271867391828132713292717283815251322130))).map Grid.toRows)
private def box12112_19_gram362_run0 : Option (Grid 12) := box12112_19_gram362_run0Rows.map Grid.ofRows
private theorem box12112_19_gram362_run0_eq : (box12112_19_gram361_left.bind (run row12112Orientation.signs 10 0x9271867391828132713292717283815251322130)) = box12112_19_gram362_run0 := by decide +kernel

private theorem box12112_19_gram362_run : box12112_19_gram361_left.bind (run row12112Orientation.signs 10 0x9271867391828132713292717283815251322130) = box12112_19_gram362_run0 :=
  box12112_19_gram362_run0_eq

private def box12112_19_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram362_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram362_left : Option (Grid 12) := box12112_19_gram362_leftRows.map Grid.ofRows
private theorem box12112_19_gram362_left_eq : splitChild? row12112Orientation.signs box12112_19_gram362_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram362_left := by decide +kernel

private def box12112_19_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram362_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram362_right : Option (Grid 12) := box12112_19_gram362_rightRows.map Grid.ofRows
private theorem box12112_19_gram362_right_eq : splitChild? row12112Orientation.signs box12112_19_gram362_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram362_right := by decide +kernel

private def box12112_19_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram362_left.bind (run row12112Orientation.signs 3 0x956293626532))).map Grid.toRows)
private def box12112_19_gram363_run0 : Option (Grid 12) := box12112_19_gram363_run0Rows.map Grid.ofRows
private theorem box12112_19_gram363_run0_eq : (box12112_19_gram362_left.bind (run row12112Orientation.signs 3 0x956293626532)) = box12112_19_gram363_run0 := by decide +kernel

private theorem box12112_19_gram363_run : box12112_19_gram362_left.bind (run row12112Orientation.signs 3 0x956293626532) = box12112_19_gram363_run0 :=
  box12112_19_gram363_run0_eq

private def box12112_19_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram363_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram363_left : Option (Grid 12) := box12112_19_gram363_leftRows.map Grid.ofRows
private theorem box12112_19_gram363_left_eq : splitChild? row12112Orientation.signs box12112_19_gram363_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram363_left := by decide +kernel

private def box12112_19_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram363_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram363_right : Option (Grid 12) := box12112_19_gram363_rightRows.map Grid.ofRows
private theorem box12112_19_gram363_right_eq : splitChild? row12112Orientation.signs box12112_19_gram363_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram363_right := by decide +kernel

private def box12112_19_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram363_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632))).map Grid.toRows)
private def box12112_19_gram364_run0 : Option (Grid 12) := box12112_19_gram364_run0Rows.map Grid.ofRows
private theorem box12112_19_gram364_run0_eq : (box12112_19_gram363_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632)) = box12112_19_gram364_run0 := by decide +kernel

private theorem box12112_19_gram364_run : box12112_19_gram363_left.bind (run row12112Orientation.signs 6 0x829692859563658253828632) = box12112_19_gram364_run0 :=
  box12112_19_gram364_run0_eq

def box12112_19_gram364 : Tree 12 := .close 6 0x829692859563658253828632
private theorem box12112_19_gram364_checked : box12112_19_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram364_run (by decide +kernel)

private def box12112_19_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram363_right.bind (run row12112Orientation.signs 15 0x632161946482849142515496956391829286428565825382518286328132))).map Grid.toRows)
private def box12112_19_gram365_run0 : Option (Grid 12) := box12112_19_gram365_run0Rows.map Grid.ofRows
private theorem box12112_19_gram365_run0_eq : (box12112_19_gram363_right.bind (run row12112Orientation.signs 15 0x632161946482849142515496956391829286428565825382518286328132)) = box12112_19_gram365_run0 := by decide +kernel

private theorem box12112_19_gram365_run : box12112_19_gram363_right.bind (run row12112Orientation.signs 15 0x632161946482849142515496956391829286428565825382518286328132) = box12112_19_gram365_run0 :=
  box12112_19_gram365_run0_eq

def box12112_19_gram365 : Tree 12 := .close 15 0x632161946482849142515496956391829286428565825382518286328132
private theorem box12112_19_gram365_checked : box12112_19_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram365_run (by decide +kernel)

def box12112_19_gram363 : Tree 12 := .split 3 0x956293626532 2 8 (-104195473702613) box12112_19_gram364 box12112_19_gram365
private theorem box12112_19_gram363_checked : box12112_19_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram363_run box12112_19_gram363_left_eq box12112_19_gram363_right_eq box12112_19_gram364_checked box12112_19_gram365_checked

private def box12112_19_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram362_right.bind (run row12112Orientation.signs 9 0xb26380638632b16586737632653261326032))).map Grid.toRows)
private def box12112_19_gram366_run0 : Option (Grid 12) := box12112_19_gram366_run0Rows.map Grid.ofRows
private theorem box12112_19_gram366_run0_eq : (box12112_19_gram362_right.bind (run row12112Orientation.signs 9 0xb26380638632b16586737632653261326032)) = box12112_19_gram366_run0 := by decide +kernel

private theorem box12112_19_gram366_run : box12112_19_gram362_right.bind (run row12112Orientation.signs 9 0xb26380638632b16586737632653261326032) = box12112_19_gram366_run0 :=
  box12112_19_gram366_run0_eq

private def box12112_19_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram366_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram366_left : Option (Grid 12) := box12112_19_gram366_leftRows.map Grid.ofRows
private theorem box12112_19_gram366_left_eq : splitChild? row12112Orientation.signs box12112_19_gram366_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram366_left := by decide +kernel

private def box12112_19_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram366_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram366_right : Option (Grid 12) := box12112_19_gram366_rightRows.map Grid.ofRows
private theorem box12112_19_gram366_right_eq : splitChild? row12112Orientation.signs box12112_19_gram366_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram366_right := by decide +kernel

private def box12112_19_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram366_left.bind (run row12112Orientation.signs 9 0x631061946480849191829286863281328032))).map Grid.toRows)
private def box12112_19_gram367_run0 : Option (Grid 12) := box12112_19_gram367_run0Rows.map Grid.ofRows
private theorem box12112_19_gram367_run0_eq : (box12112_19_gram366_left.bind (run row12112Orientation.signs 9 0x631061946480849191829286863281328032)) = box12112_19_gram367_run0 := by decide +kernel

private theorem box12112_19_gram367_run : box12112_19_gram366_left.bind (run row12112Orientation.signs 9 0x631061946480849191829286863281328032) = box12112_19_gram367_run0 :=
  box12112_19_gram367_run0_eq

def box12112_19_gram367 : Tree 12 := .close 9 0x631061946480849191829286863281328032
private theorem box12112_19_gram367_checked : box12112_19_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram367_run (by decide +kernel)

private def box12112_19_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram366_right.bind (run row12112Orientation.signs 28 0x217371b272b1b271b1a5b563b263a182b372b172a821b263b372a251a194b2639182b37271329286b2767683728365825382518286328132))).map Grid.toRows)
private def box12112_19_gram368_run0 : Option (Grid 12) := box12112_19_gram368_run0Rows.map Grid.ofRows
private theorem box12112_19_gram368_run0_eq : (box12112_19_gram366_right.bind (run row12112Orientation.signs 28 0x217371b272b1b271b1a5b563b263a182b372b172a821b263b372a251a194b2639182b37271329286b2767683728365825382518286328132)) = box12112_19_gram368_run0 := by decide +kernel

private theorem box12112_19_gram368_run : box12112_19_gram366_right.bind (run row12112Orientation.signs 28 0x217371b272b1b271b1a5b563b263a182b372b172a821b263b372a251a194b2639182b37271329286b2767683728365825382518286328132) = box12112_19_gram368_run0 :=
  box12112_19_gram368_run0_eq

def box12112_19_gram368 : Tree 12 := .close 28 0x217371b272b1b271b1a5b563b263a182b372b172a821b263b372a251a194b2639182b37271329286b2767683728365825382518286328132
private theorem box12112_19_gram368_checked : box12112_19_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram368_run (by decide +kernel)

def box12112_19_gram366 : Tree 12 := .split 9 0xb26380638632b16586737632653261326032 2 8 (-104195473702613) box12112_19_gram367 box12112_19_gram368
private theorem box12112_19_gram366_checked : box12112_19_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram366_run box12112_19_gram366_left_eq box12112_19_gram366_right_eq box12112_19_gram367_checked box12112_19_gram368_checked

def box12112_19_gram362 : Tree 12 := .split 10 0x9271867391828132713292717283815251322130 3 6 (-42301336500868) box12112_19_gram363 box12112_19_gram366
private theorem box12112_19_gram362_checked : box12112_19_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram362_run box12112_19_gram362_left_eq box12112_19_gram362_right_eq box12112_19_gram363_checked box12112_19_gram366_checked

private def box12112_19_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram361_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130))).map Grid.toRows)
private def box12112_19_gram369_run0 : Option (Grid 12) := box12112_19_gram369_run0Rows.map Grid.ofRows
private theorem box12112_19_gram369_run0_eq : (box12112_19_gram361_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130)) = box12112_19_gram369_run0 := by decide +kernel

private theorem box12112_19_gram369_run : box12112_19_gram361_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130) = box12112_19_gram369_run0 :=
  box12112_19_gram369_run0_eq

private def box12112_19_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram369_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram369_left : Option (Grid 12) := box12112_19_gram369_leftRows.map Grid.ofRows
private theorem box12112_19_gram369_left_eq : splitChild? row12112Orientation.signs box12112_19_gram369_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram369_left := by decide +kernel

private def box12112_19_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram369_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram369_right : Option (Grid 12) := box12112_19_gram369_rightRows.map Grid.ofRows
private theorem box12112_19_gram369_right_eq : splitChild? row12112Orientation.signs box12112_19_gram369_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram369_right := by decide +kernel

private def box12112_19_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram369_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532))).map Grid.toRows)
private def box12112_19_gram370_run0 : Option (Grid 12) := box12112_19_gram370_run0Rows.map Grid.ofRows
private theorem box12112_19_gram370_run0_eq : (box12112_19_gram369_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532)) = box12112_19_gram370_run0 := by decide +kernel

private theorem box12112_19_gram370_run : box12112_19_gram369_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532) = box12112_19_gram370_run0 :=
  box12112_19_gram370_run0_eq

def box12112_19_gram370 : Tree 12 := .close 10 0x9862865265988296928692858673956286326532
private theorem box12112_19_gram370_checked : box12112_19_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram370_run (by decide +kernel)

private theorem box12112_19_gram371_run : box12112_19_gram369_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram369_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram369_right

private def box12112_19_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram369_right 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram371_left : Option (Grid 12) := box12112_19_gram371_leftRows.map Grid.ofRows
private theorem box12112_19_gram371_left_eq : splitChild? row12112Orientation.signs box12112_19_gram369_right 0 0 2 8 (-104195473702613) false = box12112_19_gram371_left := by decide +kernel

private def box12112_19_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram369_right 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram371_right : Option (Grid 12) := box12112_19_gram371_rightRows.map Grid.ofRows
private theorem box12112_19_gram371_right_eq : splitChild? row12112Orientation.signs box12112_19_gram369_right 0 0 2 8 (-104195473702613) true = box12112_19_gram371_right := by decide +kernel

private def box12112_19_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram371_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_19_gram372_run0 : Option (Grid 12) := box12112_19_gram372_run0Rows.map Grid.ofRows
private theorem box12112_19_gram372_run0_eq : (box12112_19_gram371_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_19_gram372_run0 := by decide +kernel

private theorem box12112_19_gram372_run : box12112_19_gram371_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_19_gram372_run0 :=
  box12112_19_gram372_run0_eq

def box12112_19_gram372 : Tree 12 := .close 2 0x82968632
private theorem box12112_19_gram372_checked : box12112_19_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram371_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram372_run (by decide +kernel)

private def box12112_19_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram371_right.bind (run row12112Orientation.signs 23 0x92869285869295628632927182969286918286328132927192869183867381739362865276326532713272838132))).map Grid.toRows)
private def box12112_19_gram373_run0 : Option (Grid 12) := box12112_19_gram373_run0Rows.map Grid.ofRows
private theorem box12112_19_gram373_run0_eq : (box12112_19_gram371_right.bind (run row12112Orientation.signs 23 0x92869285869295628632927182969286918286328132927192869183867381739362865276326532713272838132)) = box12112_19_gram373_run0 := by decide +kernel

private theorem box12112_19_gram373_run : box12112_19_gram371_right.bind (run row12112Orientation.signs 23 0x92869285869295628632927182969286918286328132927192869183867381739362865276326532713272838132) = box12112_19_gram373_run0 :=
  box12112_19_gram373_run0_eq

def box12112_19_gram373 : Tree 12 := .close 23 0x92869285869295628632927182969286918286328132927192869183867381739362865276326532713272838132
private theorem box12112_19_gram373_checked : box12112_19_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram371_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram373_run (by decide +kernel)

def box12112_19_gram371 : Tree 12 := .split 0 0x0 2 8 (-104195473702613) box12112_19_gram372 box12112_19_gram373
private theorem box12112_19_gram371_checked : box12112_19_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram371_run box12112_19_gram371_left_eq box12112_19_gram371_right_eq box12112_19_gram372_checked box12112_19_gram373_checked

def box12112_19_gram369 : Tree 12 := .split 7 0x9271918393629271728381322130 3 6 (-42301336500868) box12112_19_gram370 box12112_19_gram371
private theorem box12112_19_gram369_checked : box12112_19_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram361_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram369_run box12112_19_gram369_left_eq box12112_19_gram369_right_eq box12112_19_gram370_checked box12112_19_gram371_checked

def box12112_19_gram361 : Tree 12 := .split 0 0x0 2 3 (72214868634466) box12112_19_gram362 box12112_19_gram369
private theorem box12112_19_gram361_checked : box12112_19_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram361_run box12112_19_gram361_left_eq box12112_19_gram361_right_eq box12112_19_gram362_checked box12112_19_gram369_checked

private def box12112_19_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram360_right.bind (run row12112Orientation.signs 2 0x42857283))).map Grid.toRows)
private def box12112_19_gram374_run0 : Option (Grid 12) := box12112_19_gram374_run0Rows.map Grid.ofRows
private theorem box12112_19_gram374_run0_eq : (box12112_19_gram360_right.bind (run row12112Orientation.signs 2 0x42857283)) = box12112_19_gram374_run0 := by decide +kernel

private theorem box12112_19_gram374_run : box12112_19_gram360_right.bind (run row12112Orientation.signs 2 0x42857283) = box12112_19_gram374_run0 :=
  box12112_19_gram374_run0_eq

private def box12112_19_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram374_run0 0 0 2 3 (72214868634466) false).map Grid.toRows)
private def box12112_19_gram374_left : Option (Grid 12) := box12112_19_gram374_leftRows.map Grid.ofRows
private theorem box12112_19_gram374_left_eq : splitChild? row12112Orientation.signs box12112_19_gram374_run0 0 0 2 3 (72214868634466) false = box12112_19_gram374_left := by decide +kernel

private def box12112_19_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram374_run0 0 0 2 3 (72214868634466) true).map Grid.toRows)
private def box12112_19_gram374_right : Option (Grid 12) := box12112_19_gram374_rightRows.map Grid.ofRows
private theorem box12112_19_gram374_right_eq : splitChild? row12112Orientation.signs box12112_19_gram374_run0 0 0 2 3 (72214868634466) true = box12112_19_gram374_right := by decide +kernel

private def box12112_19_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram374_left.bind (run row12112Orientation.signs 11 0x4210b165728353825182865265328132513292712130))).map Grid.toRows)
private def box12112_19_gram375_run0 : Option (Grid 12) := box12112_19_gram375_run0Rows.map Grid.ofRows
private theorem box12112_19_gram375_run0_eq : (box12112_19_gram374_left.bind (run row12112Orientation.signs 11 0x4210b165728353825182865265328132513292712130)) = box12112_19_gram375_run0 := by decide +kernel

private theorem box12112_19_gram375_run : box12112_19_gram374_left.bind (run row12112Orientation.signs 11 0x4210b165728353825182865265328132513292712130) = box12112_19_gram375_run0 :=
  box12112_19_gram375_run0_eq

private def box12112_19_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram375_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram375_left : Option (Grid 12) := box12112_19_gram375_leftRows.map Grid.ofRows
private theorem box12112_19_gram375_left_eq : splitChild? row12112Orientation.signs box12112_19_gram375_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram375_left := by decide +kernel

private def box12112_19_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram375_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram375_right : Option (Grid 12) := box12112_19_gram375_rightRows.map Grid.ofRows
private theorem box12112_19_gram375_right_eq : splitChild? row12112Orientation.signs box12112_19_gram375_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram375_right := by decide +kernel

private def box12112_19_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram375_left.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_19_gram376_run0 : Option (Grid 12) := box12112_19_gram376_run0Rows.map Grid.ofRows
private theorem box12112_19_gram376_run0_eq : (box12112_19_gram375_left.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_19_gram376_run0 := by decide +kernel

private theorem box12112_19_gram376_run : box12112_19_gram375_left.bind (run row12112Orientation.signs 2 0x93626132) = box12112_19_gram376_run0 :=
  box12112_19_gram376_run0_eq

private def box12112_19_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram376_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram376_left : Option (Grid 12) := box12112_19_gram376_leftRows.map Grid.ofRows
private theorem box12112_19_gram376_left_eq : splitChild? row12112Orientation.signs box12112_19_gram376_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram376_left := by decide +kernel

private def box12112_19_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram376_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram376_right : Option (Grid 12) := box12112_19_gram376_rightRows.map Grid.ofRows
private theorem box12112_19_gram376_right_eq : splitChild? row12112Orientation.signs box12112_19_gram376_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram376_right := by decide +kernel

private def box12112_19_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram376_left.bind (run row12112Orientation.signs 17 0x86428432428142518431432143105496956395824081403143819283658286328132))).map Grid.toRows)
private def box12112_19_gram377_run0 : Option (Grid 12) := box12112_19_gram377_run0Rows.map Grid.ofRows
private theorem box12112_19_gram377_run0_eq : (box12112_19_gram376_left.bind (run row12112Orientation.signs 17 0x86428432428142518431432143105496956395824081403143819283658286328132)) = box12112_19_gram377_run0 := by decide +kernel

private theorem box12112_19_gram377_run : box12112_19_gram376_left.bind (run row12112Orientation.signs 17 0x86428432428142518431432143105496956395824081403143819283658286328132) = box12112_19_gram377_run0 :=
  box12112_19_gram377_run0_eq

def box12112_19_gram377 : Tree 12 := .close 17 0x86428432428142518431432143105496956395824081403143819283658286328132
private theorem box12112_19_gram377_checked : box12112_19_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram376_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram377_run (by decide +kernel)

private def box12112_19_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram376_right.bind (run row12112Orientation.signs 16 0x6194918464535482918242518421549642859563958265825382518286328132))).map Grid.toRows)
private def box12112_19_gram378_run0 : Option (Grid 12) := box12112_19_gram378_run0Rows.map Grid.ofRows
private theorem box12112_19_gram378_run0_eq : (box12112_19_gram376_right.bind (run row12112Orientation.signs 16 0x6194918464535482918242518421549642859563958265825382518286328132)) = box12112_19_gram378_run0 := by decide +kernel

private theorem box12112_19_gram378_run : box12112_19_gram376_right.bind (run row12112Orientation.signs 16 0x6194918464535482918242518421549642859563958265825382518286328132) = box12112_19_gram378_run0 :=
  box12112_19_gram378_run0_eq

def box12112_19_gram378 : Tree 12 := .close 16 0x6194918464535482918242518421549642859563958265825382518286328132
private theorem box12112_19_gram378_checked : box12112_19_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram376_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram378_run (by decide +kernel)

def box12112_19_gram376 : Tree 12 := .split 2 0x93626132 2 8 (-81242858479229) box12112_19_gram377 box12112_19_gram378
private theorem box12112_19_gram376_checked : box12112_19_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram375_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram376_run box12112_19_gram376_left_eq box12112_19_gram376_right_eq box12112_19_gram377_checked box12112_19_gram378_checked

private def box12112_19_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram375_right.bind (run row12112Orientation.signs 32 0xb231b321b387b1a5a194b873b2639182b832b532b3875386928686b3b873b863b263b387b873b863b132b387b873b863b387b873b863b387b873b863b372b2767683b26386326532))).map Grid.toRows)
private def box12112_19_gram379_run0 : Option (Grid 12) := box12112_19_gram379_run0Rows.map Grid.ofRows
private theorem box12112_19_gram379_run0_eq : (box12112_19_gram375_right.bind (run row12112Orientation.signs 32 0xb231b321b387b1a5a194b873b2639182b832b532b3875386928686b3b873b863b263b387b873b863b132b387b873b863b387b873b863b387b873b863b372b2767683b26386326532)) = box12112_19_gram379_run0 := by decide +kernel

private def box12112_19_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram379_run0.bind (run row12112Orientation.signs 4 0xb231b321b387b1a5))).map Grid.toRows)
private def box12112_19_gram379_run32 : Option (Grid 12) := box12112_19_gram379_run32Rows.map Grid.ofRows
private theorem box12112_19_gram379_run32_eq : (box12112_19_gram379_run0.bind (run row12112Orientation.signs 4 0xb231b321b387b1a5)) = box12112_19_gram379_run32 := by decide +kernel

private theorem box12112_19_gram379_run : box12112_19_gram375_right.bind (run row12112Orientation.signs 36 0xb231b321b387b1a5a194b873b2639182b832b532b3875386928686b3b873b863b263b387b873b863b132b387b873b863b387b873b863b387b873b863b372b2767683b26386326532) = box12112_19_gram379_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb231b321b387b1a5a194b873b2639182b832b532b3875386928686b3b873b863b263b387b873b863b132b387b873b863b387b873b863b387b873b863b372b2767683b26386326532 box12112_19_gram379_run0_eq (box12112_19_gram379_run32_eq)

def box12112_19_gram379 : Tree 12 := .close 36 0xb231b321b387b1a5a194b873b2639182b832b532b3875386928686b3b873b863b263b387b873b863b132b387b873b863b387b873b863b387b873b863b372b2767683b26386326532
private theorem box12112_19_gram379_checked : box12112_19_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram379_run (by decide +kernel)

def box12112_19_gram375 : Tree 12 := .split 11 0x4210b165728353825182865265328132513292712130 3 6 (-42301336500868) box12112_19_gram376 box12112_19_gram379
private theorem box12112_19_gram375_checked : box12112_19_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram375_run box12112_19_gram375_left_eq box12112_19_gram375_right_eq box12112_19_gram376_checked box12112_19_gram379_checked

private def box12112_19_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram374_right.bind (run row12112Orientation.signs 6 0x867376327032421072832130))).map Grid.toRows)
private def box12112_19_gram380_run0 : Option (Grid 12) := box12112_19_gram380_run0Rows.map Grid.ofRows
private theorem box12112_19_gram380_run0_eq : (box12112_19_gram374_right.bind (run row12112Orientation.signs 6 0x867376327032421072832130)) = box12112_19_gram380_run0 := by decide +kernel

private theorem box12112_19_gram380_run : box12112_19_gram374_right.bind (run row12112Orientation.signs 6 0x867376327032421072832130) = box12112_19_gram380_run0 :=
  box12112_19_gram380_run0_eq

private def box12112_19_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram380_run0 0 0 3 6 (-42301336500868) false).map Grid.toRows)
private def box12112_19_gram380_left : Option (Grid 12) := box12112_19_gram380_leftRows.map Grid.ofRows
private theorem box12112_19_gram380_left_eq : splitChild? row12112Orientation.signs box12112_19_gram380_run0 0 0 3 6 (-42301336500868) false = box12112_19_gram380_left := by decide +kernel

private def box12112_19_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram380_run0 0 0 3 6 (-42301336500868) true).map Grid.toRows)
private def box12112_19_gram380_right : Option (Grid 12) := box12112_19_gram380_rightRows.map Grid.ofRows
private theorem box12112_19_gram380_right_eq : splitChild? row12112Orientation.signs box12112_19_gram380_run0 0 0 3 6 (-42301336500868) true = box12112_19_gram380_right := by decide +kernel

private def box12112_19_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram380_left.bind (run row12112Orientation.signs 4 0x9286863265326132))).map Grid.toRows)
private def box12112_19_gram381_run0 : Option (Grid 12) := box12112_19_gram381_run0Rows.map Grid.ofRows
private theorem box12112_19_gram381_run0_eq : (box12112_19_gram380_left.bind (run row12112Orientation.signs 4 0x9286863265326132)) = box12112_19_gram381_run0 := by decide +kernel

private theorem box12112_19_gram381_run : box12112_19_gram380_left.bind (run row12112Orientation.signs 4 0x9286863265326132) = box12112_19_gram381_run0 :=
  box12112_19_gram381_run0_eq

private def box12112_19_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram381_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram381_left : Option (Grid 12) := box12112_19_gram381_leftRows.map Grid.ofRows
private theorem box12112_19_gram381_left_eq : splitChild? row12112Orientation.signs box12112_19_gram381_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram381_left := by decide +kernel

private def box12112_19_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram381_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram381_right : Option (Grid 12) := box12112_19_gram381_rightRows.map Grid.ofRows
private theorem box12112_19_gram381_right_eq : splitChild? row12112Orientation.signs box12112_19_gram381_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram381_right := by decide +kernel

private def box12112_19_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram381_left.bind (run row12112Orientation.signs 27 0x632121303210619821977296819692869285768371839563816386926592958291829362927161989286728371835382918286328132))).map Grid.toRows)
private def box12112_19_gram382_run0 : Option (Grid 12) := box12112_19_gram382_run0Rows.map Grid.ofRows
private theorem box12112_19_gram382_run0_eq : (box12112_19_gram381_left.bind (run row12112Orientation.signs 27 0x632121303210619821977296819692869285768371839563816386926592958291829362927161989286728371835382918286328132)) = box12112_19_gram382_run0 := by decide +kernel

private theorem box12112_19_gram382_run : box12112_19_gram381_left.bind (run row12112Orientation.signs 27 0x632121303210619821977296819692869285768371839563816386926592958291829362927161989286728371835382918286328132) = box12112_19_gram382_run0 :=
  box12112_19_gram382_run0_eq

def box12112_19_gram382 : Tree 12 := .close 27 0x632121303210619821977296819692869285768371839563816386926592958291829362927161989286728371835382918286328132
private theorem box12112_19_gram382_checked : box12112_19_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram382_run (by decide +kernel)

private def box12112_19_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram381_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_19_gram383_run0 : Option (Grid 12) := box12112_19_gram383_run0Rows.map Grid.ofRows
private theorem box12112_19_gram383_run0_eq : (box12112_19_gram381_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_19_gram383_run0 := by decide +kernel

private theorem box12112_19_gram383_run : box12112_19_gram381_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_19_gram383_run0 :=
  box12112_19_gram383_run0_eq

def box12112_19_gram383 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_19_gram383_checked : box12112_19_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram381_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram383_run (by decide +kernel)

def box12112_19_gram381 : Tree 12 := .split 4 0x9286863265326132 2 8 (-81242858479229) box12112_19_gram382 box12112_19_gram383
private theorem box12112_19_gram381_checked : box12112_19_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram380_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram381_run box12112_19_gram381_left_eq box12112_19_gram381_right_eq box12112_19_gram382_checked box12112_19_gram383_checked

private def box12112_19_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram380_right.bind (run row12112Orientation.signs 2 0x92716032))).map Grid.toRows)
private def box12112_19_gram384_run0 : Option (Grid 12) := box12112_19_gram384_run0Rows.map Grid.ofRows
private theorem box12112_19_gram384_run0_eq : (box12112_19_gram380_right.bind (run row12112Orientation.signs 2 0x92716032)) = box12112_19_gram384_run0 := by decide +kernel

private theorem box12112_19_gram384_run : box12112_19_gram380_right.bind (run row12112Orientation.signs 2 0x92716032) = box12112_19_gram384_run0 :=
  box12112_19_gram384_run0_eq

private def box12112_19_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram384_run0 0 0 2 8 (-81242858479229) false).map Grid.toRows)
private def box12112_19_gram384_left : Option (Grid 12) := box12112_19_gram384_leftRows.map Grid.ofRows
private theorem box12112_19_gram384_left_eq : splitChild? row12112Orientation.signs box12112_19_gram384_run0 0 0 2 8 (-81242858479229) false = box12112_19_gram384_left := by decide +kernel

private def box12112_19_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram384_run0 0 0 2 8 (-81242858479229) true).map Grid.toRows)
private def box12112_19_gram384_right : Option (Grid 12) := box12112_19_gram384_rightRows.map Grid.ofRows
private theorem box12112_19_gram384_right_eq : splitChild? row12112Orientation.signs box12112_19_gram384_run0 0 0 2 8 (-81242858479229) true = box12112_19_gram384_right := by decide +kernel

private def box12112_19_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram384_left.bind (run row12112Orientation.signs 20 0x63106194648384914391869090869182908293629062927190719021928671839182863281328032))).map Grid.toRows)
private def box12112_19_gram385_run0 : Option (Grid 12) := box12112_19_gram385_run0Rows.map Grid.ofRows
private theorem box12112_19_gram385_run0_eq : (box12112_19_gram384_left.bind (run row12112Orientation.signs 20 0x63106194648384914391869090869182908293629062927190719021928671839182863281328032)) = box12112_19_gram385_run0 := by decide +kernel

private theorem box12112_19_gram385_run : box12112_19_gram384_left.bind (run row12112Orientation.signs 20 0x63106194648384914391869090869182908293629062927190719021928671839182863281328032) = box12112_19_gram385_run0 :=
  box12112_19_gram385_run0_eq

def box12112_19_gram385 : Tree 12 := .close 20 0x63106194648384914391869090869182908293629062927190719021928671839182863281328032
private theorem box12112_19_gram385_checked : box12112_19_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram384_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram385_run (by decide +kernel)

private def box12112_19_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram384_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_19_gram386_run0 : Option (Grid 12) := box12112_19_gram386_run0Rows.map Grid.ofRows
private theorem box12112_19_gram386_run0_eq : (box12112_19_gram384_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_19_gram386_run0 := by decide +kernel

private theorem box12112_19_gram386_run : box12112_19_gram384_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_19_gram386_run0 :=
  box12112_19_gram386_run0_eq

def box12112_19_gram386 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_19_gram386_checked : box12112_19_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram386_run (by decide +kernel)

def box12112_19_gram384 : Tree 12 := .split 2 0x92716032 2 8 (-81242858479229) box12112_19_gram385 box12112_19_gram386
private theorem box12112_19_gram384_checked : box12112_19_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram384_run box12112_19_gram384_left_eq box12112_19_gram384_right_eq box12112_19_gram385_checked box12112_19_gram386_checked

def box12112_19_gram380 : Tree 12 := .split 6 0x867376327032421072832130 3 6 (-42301336500868) box12112_19_gram381 box12112_19_gram384
private theorem box12112_19_gram380_checked : box12112_19_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram380_run box12112_19_gram380_left_eq box12112_19_gram380_right_eq box12112_19_gram381_checked box12112_19_gram384_checked

def box12112_19_gram374 : Tree 12 := .split 2 0x42857283 2 3 (72214868634466) box12112_19_gram375 box12112_19_gram380
private theorem box12112_19_gram374_checked : box12112_19_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram374_run box12112_19_gram374_left_eq box12112_19_gram374_right_eq box12112_19_gram375_checked box12112_19_gram380_checked

def box12112_19_gram360 : Tree 12 := .split 6 0x613051207263506365326032 2 8 (-92719166090921) box12112_19_gram361 box12112_19_gram374
private theorem box12112_19_gram360_checked : box12112_19_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram344_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram360_run box12112_19_gram360_left_eq box12112_19_gram360_right_eq box12112_19_gram361_checked box12112_19_gram374_checked

def box12112_19_gram344 : Tree 12 := .split 0 0x0 3 6 (-54195792629854) box12112_19_gram345 box12112_19_gram360
theorem box12112_19_gram344_checked : box12112_19_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram320_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram344_run box12112_19_gram344_left_eq box12112_19_gram344_right_eq box12112_19_gram345_checked box12112_19_gram360_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
