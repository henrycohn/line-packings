module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_31_gram580_run : box12112_31_gram579_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram579_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram579_left

private def box12112_31_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram579_left 0 0 2 8 (-97653386698534) false).map Grid.toRows)
private def box12112_31_gram580_left : Option (Grid 12) := box12112_31_gram580_leftRows.map Grid.ofRows
private theorem box12112_31_gram580_left_eq : splitChild? row12112Orientation.signs box12112_31_gram579_left 0 0 2 8 (-97653386698534) false = box12112_31_gram580_left := by decide +kernel

private def box12112_31_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram579_left 0 0 2 8 (-97653386698534) true).map Grid.toRows)
private def box12112_31_gram580_right : Option (Grid 12) := box12112_31_gram580_rightRows.map Grid.ofRows
private theorem box12112_31_gram580_right_eq : splitChild? row12112Orientation.signs box12112_31_gram579_left 0 0 2 8 (-97653386698534) true = box12112_31_gram580_right := by decide +kernel

private theorem box12112_31_gram581_run : box12112_31_gram580_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram580_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram580_left

private def box12112_31_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram580_left 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram581_left : Option (Grid 12) := box12112_31_gram581_leftRows.map Grid.ofRows
private theorem box12112_31_gram581_left_eq : splitChild? row12112Orientation.signs box12112_31_gram580_left 0 0 2 3 (77549299592455) false = box12112_31_gram581_left := by decide +kernel

private def box12112_31_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram580_left 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram581_right : Option (Grid 12) := box12112_31_gram581_rightRows.map Grid.ofRows
private theorem box12112_31_gram581_right_eq : splitChild? row12112Orientation.signs box12112_31_gram580_left 0 0 2 3 (77549299592455) true = box12112_31_gram581_right := by decide +kernel

private def box12112_31_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram581_left.bind (run row12112Orientation.signs 5 0x51625062653261322130))).map Grid.toRows)
private def box12112_31_gram582_run0 : Option (Grid 12) := box12112_31_gram582_run0Rows.map Grid.ofRows
private theorem box12112_31_gram582_run0_eq : (box12112_31_gram581_left.bind (run row12112Orientation.signs 5 0x51625062653261322130)) = box12112_31_gram582_run0 := by decide +kernel

private theorem box12112_31_gram582_run : box12112_31_gram581_left.bind (run row12112Orientation.signs 5 0x51625062653261322130) = box12112_31_gram582_run0 :=
  box12112_31_gram582_run0_eq

private def box12112_31_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram582_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram582_left : Option (Grid 12) := box12112_31_gram582_leftRows.map Grid.ofRows
private theorem box12112_31_gram582_left_eq : splitChild? row12112Orientation.signs box12112_31_gram582_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram582_left := by decide +kernel

private def box12112_31_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram582_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram582_right : Option (Grid 12) := box12112_31_gram582_rightRows.map Grid.ofRows
private theorem box12112_31_gram582_right_eq : splitChild? row12112Orientation.signs box12112_31_gram582_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram582_right := by decide +kernel

private def box12112_31_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram582_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_31_gram583_run0 : Option (Grid 12) := box12112_31_gram583_run0Rows.map Grid.ofRows
private theorem box12112_31_gram583_run0_eq : (box12112_31_gram582_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_31_gram583_run0 := by decide +kernel

private theorem box12112_31_gram583_run : box12112_31_gram582_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_31_gram583_run0 :=
  box12112_31_gram583_run0_eq

private def box12112_31_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram583_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram583_left : Option (Grid 12) := box12112_31_gram583_leftRows.map Grid.ofRows
private theorem box12112_31_gram583_left_eq : splitChild? row12112Orientation.signs box12112_31_gram583_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram583_left := by decide +kernel

private def box12112_31_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram583_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram583_right : Option (Grid 12) := box12112_31_gram583_rightRows.map Grid.ofRows
private theorem box12112_31_gram583_right_eq : splitChild? row12112Orientation.signs box12112_31_gram583_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram583_right := by decide +kernel

private def box12112_31_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram583_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram584_run0 : Option (Grid 12) := box12112_31_gram584_run0Rows.map Grid.ofRows
private theorem box12112_31_gram584_run0_eq : (box12112_31_gram583_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram584_run0 := by decide +kernel

private theorem box12112_31_gram584_run : box12112_31_gram583_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram584_run0 :=
  box12112_31_gram584_run0_eq

private def box12112_31_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram584_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram584_left : Option (Grid 12) := box12112_31_gram584_leftRows.map Grid.ofRows
private theorem box12112_31_gram584_left_eq : splitChild? row12112Orientation.signs box12112_31_gram584_run0 0 0 2 3 (69695433681711) false = box12112_31_gram584_left := by decide +kernel

private def box12112_31_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram584_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram584_right : Option (Grid 12) := box12112_31_gram584_rightRows.map Grid.ofRows
private theorem box12112_31_gram584_right_eq : splitChild? row12112Orientation.signs box12112_31_gram584_run0 0 0 2 3 (69695433681711) true = box12112_31_gram584_right := by decide +kernel

private def box12112_31_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram584_left.bind (run row12112Orientation.signs 32 0x86438492846243626481428143614251864143218690648054969562849143919271907142519086918293629062653281327132513280327032928672838163806353828632613260322130))).map Grid.toRows)
private def box12112_31_gram585_run0 : Option (Grid 12) := box12112_31_gram585_run0Rows.map Grid.ofRows
private theorem box12112_31_gram585_run0_eq : (box12112_31_gram584_left.bind (run row12112Orientation.signs 32 0x86438492846243626481428143614251864143218690648054969562849143919271907142519086918293629062653281327132513280327032928672838163806353828632613260322130)) = box12112_31_gram585_run0 := by decide +kernel

private def box12112_31_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram585_run0.bind (run row12112Orientation.signs 6 0x864384928462436264814281))).map Grid.toRows)
private def box12112_31_gram585_run32 : Option (Grid 12) := box12112_31_gram585_run32Rows.map Grid.ofRows
private theorem box12112_31_gram585_run32_eq : (box12112_31_gram585_run0.bind (run row12112Orientation.signs 6 0x864384928462436264814281)) = box12112_31_gram585_run32 := by decide +kernel

private theorem box12112_31_gram585_run : box12112_31_gram584_left.bind (run row12112Orientation.signs 38 0x86438492846243626481428143614251864143218690648054969562849143919271907142519086918293629062653281327132513280327032928672838163806353828632613260322130) = box12112_31_gram585_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x86438492846243626481428143614251864143218690648054969562849143919271907142519086918293629062653281327132513280327032928672838163806353828632613260322130 box12112_31_gram585_run0_eq (box12112_31_gram585_run32_eq)

def box12112_31_gram585 : Tree 12 := .close 38 0x86438492846243626481428143614251864143218690648054969562849143919271907142519086918293629062653281327132513280327032928672838163806353828632613260322130
private theorem box12112_31_gram585_checked : box12112_31_gram585.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram584_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram585_run (by decide +kernel)

private def box12112_31_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram584_right.bind (run row12112Orientation.signs 28 0x8096906580638692958286326532503292719071829691727132703292719286728391837183936290628152863281325132603292712130))).map Grid.toRows)
private def box12112_31_gram586_run0 : Option (Grid 12) := box12112_31_gram586_run0Rows.map Grid.ofRows
private theorem box12112_31_gram586_run0_eq : (box12112_31_gram584_right.bind (run row12112Orientation.signs 28 0x8096906580638692958286326532503292719071829691727132703292719286728391837183936290628152863281325132603292712130)) = box12112_31_gram586_run0 := by decide +kernel

private theorem box12112_31_gram586_run : box12112_31_gram584_right.bind (run row12112Orientation.signs 28 0x8096906580638692958286326532503292719071829691727132703292719286728391837183936290628152863281325132603292712130) = box12112_31_gram586_run0 :=
  box12112_31_gram586_run0_eq

def box12112_31_gram586 : Tree 12 := .close 28 0x8096906580638692958286326532503292719071829691727132703292719286728391837183936290628152863281325132603292712130
private theorem box12112_31_gram586_checked : box12112_31_gram586.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram584_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram586_run (by decide +kernel)

def box12112_31_gram584 : Tree 12 := .split 1 0x7283 2 3 (69695433681711) box12112_31_gram585 box12112_31_gram586
private theorem box12112_31_gram584_checked : box12112_31_gram584.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram583_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram584_run box12112_31_gram584_left_eq box12112_31_gram584_right_eq box12112_31_gram585_checked box12112_31_gram586_checked

private def box12112_31_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram583_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b376b1657683816380636582863272838652))).map Grid.toRows)
private def box12112_31_gram587_run0 : Option (Grid 12) := box12112_31_gram587_run0Rows.map Grid.ofRows
private theorem box12112_31_gram587_run0_eq : (box12112_31_gram583_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b376b1657683816380636582863272838652)) = box12112_31_gram587_run0 := by decide +kernel

private theorem box12112_31_gram587_run : box12112_31_gram583_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b376b1657683816380636582863272838652) = box12112_31_gram587_run0 :=
  box12112_31_gram587_run0_eq

private def box12112_31_gram587_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram587_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram587_left : Option (Grid 12) := box12112_31_gram587_leftRows.map Grid.ofRows
private theorem box12112_31_gram587_left_eq : splitChild? row12112Orientation.signs box12112_31_gram587_run0 0 0 2 3 (69695433681711) false = box12112_31_gram587_left := by decide +kernel

private def box12112_31_gram587_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram587_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram587_right : Option (Grid 12) := box12112_31_gram587_rightRows.map Grid.ofRows
private theorem box12112_31_gram587_right_eq : splitChild? row12112Orientation.signs box12112_31_gram587_run0 0 0 2 3 (69695433681711) true = box12112_31_gram587_right := by decide +kernel

private def box12112_31_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram587_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130))).map Grid.toRows)
private def box12112_31_gram588_run0 : Option (Grid 12) := box12112_31_gram588_run0Rows.map Grid.ofRows
private theorem box12112_31_gram588_run0_eq : (box12112_31_gram587_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130)) = box12112_31_gram588_run0 := by decide +kernel

private theorem box12112_31_gram588_run : box12112_31_gram587_left.bind (run row12112Orientation.signs 7 0x8194918284618632813261322130) = box12112_31_gram588_run0 :=
  box12112_31_gram588_run0_eq

def box12112_31_gram588 : Tree 12 := .close 7 0x8194918284618632813261322130
private theorem box12112_31_gram588_checked : box12112_31_gram588.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram587_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram588_run (by decide +kernel)

private def box12112_31_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram587_right.bind (run row12112Orientation.signs 32 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194b263a98291829082b372956290526532713292719071a2519286a19472837183b2635382918251825082b3729062863281326132513280327032603292712130))).map Grid.toRows)
private def box12112_31_gram589_run0 : Option (Grid 12) := box12112_31_gram589_run0Rows.map Grid.ofRows
private theorem box12112_31_gram589_run0_eq : (box12112_31_gram587_right.bind (run row12112Orientation.signs 32 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194b263a98291829082b372956290526532713292719071a2519286a19472837183b2635382918251825082b3729062863281326132513280327032603292712130)) = box12112_31_gram589_run0 := by decide +kernel

private def box12112_31_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram589_run0.bind (run row12112Orientation.signs 19 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194))).map Grid.toRows)
private def box12112_31_gram589_run32 : Option (Grid 12) := box12112_31_gram589_run32Rows.map Grid.ofRows
private theorem box12112_31_gram589_run32_eq : (box12112_31_gram589_run0.bind (run row12112Orientation.signs 19 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194)) = box12112_31_gram589_run32 := by decide +kernel

private theorem box12112_31_gram589_run : box12112_31_gram587_right.bind (run row12112Orientation.signs 51 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194b263a98291829082b372956290526532713292719071a2519286a19472837183b2635382918251825082b3729062863281326132513280327032603292712130) = box12112_31_gram589_run32 :=
  run_from_eq row12112Orientation.signs 32 19 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194b263a98291829082b372956290526532713292719071a2519286a19472837183b2635382918251825082b3729062863281326132513280327032603292712130 box12112_31_gram589_run0_eq (box12112_31_gram589_run32_eq)

def box12112_31_gram589 : Tree 12 := .close 51 0x61b7b1a5a19461947683b563a98265826482b372b17284919271a2514251869054969086a194b263a98291829082b372956290526532713292719071a2519286a19472837183b2635382918251825082b3729062863281326132513280327032603292712130
private theorem box12112_31_gram589_checked : box12112_31_gram589.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram587_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram589_run (by decide +kernel)

def box12112_31_gram587 : Tree 12 := .split 14 0xb263b372b263b372b263b376b1657683816380636582863272838652 2 3 (69695433681711) box12112_31_gram588 box12112_31_gram589
private theorem box12112_31_gram587_checked : box12112_31_gram587.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram583_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram587_run box12112_31_gram587_left_eq box12112_31_gram587_right_eq box12112_31_gram588_checked box12112_31_gram589_checked

def box12112_31_gram583 : Tree 12 := .split 2 0x86737263 2 8 (-108857933793625) box12112_31_gram584 box12112_31_gram587
private theorem box12112_31_gram583_checked : box12112_31_gram583.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram582_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram583_run box12112_31_gram583_left_eq box12112_31_gram583_right_eq box12112_31_gram584_checked box12112_31_gram587_checked

private def box12112_31_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram582_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_31_gram590_run0 : Option (Grid 12) := box12112_31_gram590_run0Rows.map Grid.ofRows
private theorem box12112_31_gram590_run0_eq : (box12112_31_gram582_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_31_gram590_run0 := by decide +kernel

private theorem box12112_31_gram590_run : box12112_31_gram582_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_31_gram590_run0 :=
  box12112_31_gram590_run0_eq

private def box12112_31_gram590_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram590_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram590_left : Option (Grid 12) := box12112_31_gram590_leftRows.map Grid.ofRows
private theorem box12112_31_gram590_left_eq : splitChild? row12112Orientation.signs box12112_31_gram590_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram590_left := by decide +kernel

private def box12112_31_gram590_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram590_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram590_right : Option (Grid 12) := box12112_31_gram590_rightRows.map Grid.ofRows
private theorem box12112_31_gram590_right_eq : splitChild? row12112Orientation.signs box12112_31_gram590_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram590_right := by decide +kernel

private def box12112_31_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram590_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_31_gram591_run0 : Option (Grid 12) := box12112_31_gram591_run0Rows.map Grid.ofRows
private theorem box12112_31_gram591_run0_eq : (box12112_31_gram590_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_31_gram591_run0 := by decide +kernel

private theorem box12112_31_gram591_run : box12112_31_gram590_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_31_gram591_run0 :=
  box12112_31_gram591_run0_eq

private def box12112_31_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram591_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram591_left : Option (Grid 12) := box12112_31_gram591_leftRows.map Grid.ofRows
private theorem box12112_31_gram591_left_eq : splitChild? row12112Orientation.signs box12112_31_gram591_run0 0 0 2 3 (69695433681711) false = box12112_31_gram591_left := by decide +kernel

private def box12112_31_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram591_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram591_right : Option (Grid 12) := box12112_31_gram591_rightRows.map Grid.ofRows
private theorem box12112_31_gram591_right_eq : splitChild? row12112Orientation.signs box12112_31_gram591_run0 0 0 2 3 (69695433681711) true = box12112_31_gram591_right := by decide +kernel

private def box12112_31_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram591_left.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b263a982b372a251a194b2639182b3729286b276863276326532813271325132b16572835382865281526532513292712130))).map Grid.toRows)
private def box12112_31_gram592_run0 : Option (Grid 12) := box12112_31_gram592_run0Rows.map Grid.ofRows
private theorem box12112_31_gram592_run0_eq : (box12112_31_gram591_left.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b263a982b372a251a194b2639182b3729286b276863276326532813271325132b16572835382865281526532513292712130)) = box12112_31_gram592_run0 := by decide +kernel

private theorem box12112_31_gram592_run : box12112_31_gram591_left.bind (run row12112Orientation.signs 29 0x21b7b1a5a194b563b263a982b372a251a194b2639182b3729286b276863276326532813271325132b16572835382865281526532513292712130) = box12112_31_gram592_run0 :=
  box12112_31_gram592_run0_eq

def box12112_31_gram592 : Tree 12 := .close 29 0x21b7b1a5a194b563b263a982b372a251a194b2639182b3729286b276863276326532813271325132b16572835382865281526532513292712130
private theorem box12112_31_gram592_checked : box12112_31_gram592.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram591_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram592_run (by decide +kernel)

private def box12112_31_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram591_right.bind (run row12112Orientation.signs 12 0x907191837063768393629062815286325132603292712130))).map Grid.toRows)
private def box12112_31_gram593_run0 : Option (Grid 12) := box12112_31_gram593_run0Rows.map Grid.ofRows
private theorem box12112_31_gram593_run0_eq : (box12112_31_gram591_right.bind (run row12112Orientation.signs 12 0x907191837063768393629062815286325132603292712130)) = box12112_31_gram593_run0 := by decide +kernel

private theorem box12112_31_gram593_run : box12112_31_gram591_right.bind (run row12112Orientation.signs 12 0x907191837063768393629062815286325132603292712130) = box12112_31_gram593_run0 :=
  box12112_31_gram593_run0_eq

private def box12112_31_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram593_run0 0 0 3 6 (-7054349415458) false).map Grid.toRows)
private def box12112_31_gram593_left : Option (Grid 12) := box12112_31_gram593_leftRows.map Grid.ofRows
private theorem box12112_31_gram593_left_eq : splitChild? row12112Orientation.signs box12112_31_gram593_run0 0 0 3 6 (-7054349415458) false = box12112_31_gram593_left := by decide +kernel

private def box12112_31_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram593_run0 0 0 3 6 (-7054349415458) true).map Grid.toRows)
private def box12112_31_gram593_right : Option (Grid 12) := box12112_31_gram593_rightRows.map Grid.ofRows
private theorem box12112_31_gram593_right_eq : splitChild? row12112Orientation.signs box12112_31_gram593_run0 0 0 3 6 (-7054349415458) true = box12112_31_gram593_right := by decide +kernel

private def box12112_31_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram593_left.bind (run row12112Orientation.signs 19 0x6198819691838163936281329271869080639062863286909286728386739062863261326032))).map Grid.toRows)
private def box12112_31_gram594_run0 : Option (Grid 12) := box12112_31_gram594_run0Rows.map Grid.ofRows
private theorem box12112_31_gram594_run0_eq : (box12112_31_gram593_left.bind (run row12112Orientation.signs 19 0x6198819691838163936281329271869080639062863286909286728386739062863261326032)) = box12112_31_gram594_run0 := by decide +kernel

private theorem box12112_31_gram594_run : box12112_31_gram593_left.bind (run row12112Orientation.signs 19 0x6198819691838163936281329271869080639062863286909286728386739062863261326032) = box12112_31_gram594_run0 :=
  box12112_31_gram594_run0_eq

def box12112_31_gram594 : Tree 12 := .close 19 0x6198819691838163936281329271869080639062863286909286728386739062863261326032
private theorem box12112_31_gram594_checked : box12112_31_gram594.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram593_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram594_run (by decide +kernel)

private def box12112_31_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram593_right.bind (run row12112Orientation.signs 21 0x849184618690619881969182906281329271907192869183718381638632869090628652653261326032))).map Grid.toRows)
private def box12112_31_gram595_run0 : Option (Grid 12) := box12112_31_gram595_run0Rows.map Grid.ofRows
private theorem box12112_31_gram595_run0_eq : (box12112_31_gram593_right.bind (run row12112Orientation.signs 21 0x849184618690619881969182906281329271907192869183718381638632869090628652653261326032)) = box12112_31_gram595_run0 := by decide +kernel

private theorem box12112_31_gram595_run : box12112_31_gram593_right.bind (run row12112Orientation.signs 21 0x849184618690619881969182906281329271907192869183718381638632869090628652653261326032) = box12112_31_gram595_run0 :=
  box12112_31_gram595_run0_eq

def box12112_31_gram595 : Tree 12 := .close 21 0x849184618690619881969182906281329271907192869183718381638632869090628652653261326032
private theorem box12112_31_gram595_checked : box12112_31_gram595.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram593_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram595_run (by decide +kernel)

def box12112_31_gram593 : Tree 12 := .split 12 0x907191837063768393629062815286325132603292712130 3 6 (-7054349415458) box12112_31_gram594 box12112_31_gram595
private theorem box12112_31_gram593_checked : box12112_31_gram593.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram591_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram593_run box12112_31_gram593_left_eq box12112_31_gram593_right_eq box12112_31_gram594_checked box12112_31_gram595_checked

def box12112_31_gram591 : Tree 12 := .split 1 0x7283 2 3 (69695433681711) box12112_31_gram592 box12112_31_gram593
private theorem box12112_31_gram591_checked : box12112_31_gram591.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram590_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram591_run box12112_31_gram591_left_eq box12112_31_gram591_right_eq box12112_31_gram592_checked box12112_31_gram593_checked

private def box12112_31_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram590_right.bind (run row12112Orientation.signs 11 0xb263b372b276b1657683815286327632513272838652))).map Grid.toRows)
private def box12112_31_gram596_run0 : Option (Grid 12) := box12112_31_gram596_run0Rows.map Grid.ofRows
private theorem box12112_31_gram596_run0_eq : (box12112_31_gram590_right.bind (run row12112Orientation.signs 11 0xb263b372b276b1657683815286327632513272838652)) = box12112_31_gram596_run0 := by decide +kernel

private theorem box12112_31_gram596_run : box12112_31_gram590_right.bind (run row12112Orientation.signs 11 0xb263b372b276b1657683815286327632513272838652) = box12112_31_gram596_run0 :=
  box12112_31_gram596_run0_eq

private def box12112_31_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram596_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram596_left : Option (Grid 12) := box12112_31_gram596_leftRows.map Grid.ofRows
private theorem box12112_31_gram596_left_eq : splitChild? row12112Orientation.signs box12112_31_gram596_run0 0 0 2 3 (69695433681711) false = box12112_31_gram596_left := by decide +kernel

private def box12112_31_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram596_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram596_right : Option (Grid 12) := box12112_31_gram596_rightRows.map Grid.ofRows
private theorem box12112_31_gram596_right_eq : splitChild? row12112Orientation.signs box12112_31_gram596_run0 0 0 2 3 (69695433681711) true = box12112_31_gram596_right := by decide +kernel

private def box12112_31_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram596_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130))).map Grid.toRows)
private def box12112_31_gram597_run0 : Option (Grid 12) := box12112_31_gram597_run0Rows.map Grid.ofRows
private theorem box12112_31_gram597_run0_eq : (box12112_31_gram596_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130)) = box12112_31_gram597_run0 := by decide +kernel

private theorem box12112_31_gram597_run : box12112_31_gram596_left.bind (run row12112Orientation.signs 12 0x619491846483845343818461538291828632813261322130) = box12112_31_gram597_run0 :=
  box12112_31_gram597_run0_eq

def box12112_31_gram597 : Tree 12 := .close 12 0x619491846483845343818461538291828632813261322130
private theorem box12112_31_gram597_checked : box12112_31_gram597.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram596_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram597_run (by decide +kernel)

private def box12112_31_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram596_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472837183b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_31_gram598_run0 : Option (Grid 12) := box12112_31_gram598_run0Rows.map Grid.ofRows
private theorem box12112_31_gram598_run0_eq : (box12112_31_gram596_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472837183b263538291825182b3728632813251322130)) = box12112_31_gram598_run0 := by decide +kernel

private theorem box12112_31_gram598_run : box12112_31_gram596_right.bind (run row12112Orientation.signs 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472837183b263538291825182b3728632813251322130) = box12112_31_gram598_run0 :=
  box12112_31_gram598_run0_eq

def box12112_31_gram598 : Tree 12 := .close 25 0x21b7b1a5a194b563b263a9829182b372653271329271a2519286a19472837183b263538291825182b3728632813251322130
private theorem box12112_31_gram598_checked : box12112_31_gram598.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram596_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram598_run (by decide +kernel)

def box12112_31_gram596 : Tree 12 := .split 11 0xb263b372b276b1657683815286327632513272838652 2 3 (69695433681711) box12112_31_gram597 box12112_31_gram598
private theorem box12112_31_gram596_checked : box12112_31_gram596.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram590_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram596_run box12112_31_gram596_left_eq box12112_31_gram596_right_eq box12112_31_gram597_checked box12112_31_gram598_checked

def box12112_31_gram590 : Tree 12 := .split 1 0x7263 2 8 (-108857933793625) box12112_31_gram591 box12112_31_gram596
private theorem box12112_31_gram590_checked : box12112_31_gram590.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram582_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram590_run box12112_31_gram590_left_eq box12112_31_gram590_right_eq box12112_31_gram591_checked box12112_31_gram596_checked

def box12112_31_gram582 : Tree 12 := .split 5 0x51625062653261322130 3 6 (-12912544200996) box12112_31_gram583 box12112_31_gram590
private theorem box12112_31_gram582_checked : box12112_31_gram582.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram581_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram582_run box12112_31_gram582_left_eq box12112_31_gram582_right_eq box12112_31_gram583_checked box12112_31_gram590_checked

private def box12112_31_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram581_right.bind (run row12112Orientation.signs 3 0x728381322130))).map Grid.toRows)
private def box12112_31_gram599_run0 : Option (Grid 12) := box12112_31_gram599_run0Rows.map Grid.ofRows
private theorem box12112_31_gram599_run0_eq : (box12112_31_gram581_right.bind (run row12112Orientation.signs 3 0x728381322130)) = box12112_31_gram599_run0 := by decide +kernel

private theorem box12112_31_gram599_run : box12112_31_gram581_right.bind (run row12112Orientation.signs 3 0x728381322130) = box12112_31_gram599_run0 :=
  box12112_31_gram599_run0_eq

private def box12112_31_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram599_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram599_left : Option (Grid 12) := box12112_31_gram599_leftRows.map Grid.ofRows
private theorem box12112_31_gram599_left_eq : splitChild? row12112Orientation.signs box12112_31_gram599_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram599_left := by decide +kernel

private def box12112_31_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram599_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram599_right : Option (Grid 12) := box12112_31_gram599_rightRows.map Grid.ofRows
private theorem box12112_31_gram599_right_eq : splitChild? row12112Orientation.signs box12112_31_gram599_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram599_right := by decide +kernel

private def box12112_31_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram599_left.bind (run row12112Orientation.signs 10 0x9271918393629271918393629271867372638632))).map Grid.toRows)
private def box12112_31_gram600_run0 : Option (Grid 12) := box12112_31_gram600_run0Rows.map Grid.ofRows
private theorem box12112_31_gram600_run0_eq : (box12112_31_gram599_left.bind (run row12112Orientation.signs 10 0x9271918393629271918393629271867372638632)) = box12112_31_gram600_run0 := by decide +kernel

private theorem box12112_31_gram600_run : box12112_31_gram599_left.bind (run row12112Orientation.signs 10 0x9271918393629271918393629271867372638632) = box12112_31_gram600_run0 :=
  box12112_31_gram600_run0_eq

private def box12112_31_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram600_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram600_left : Option (Grid 12) := box12112_31_gram600_leftRows.map Grid.ofRows
private theorem box12112_31_gram600_left_eq : splitChild? row12112Orientation.signs box12112_31_gram600_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram600_left := by decide +kernel

private def box12112_31_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram600_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram600_right : Option (Grid 12) := box12112_31_gram600_rightRows.map Grid.ofRows
private theorem box12112_31_gram600_right_eq : splitChild? row12112Orientation.signs box12112_31_gram600_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram600_right := by decide +kernel

private def box12112_31_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram600_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_31_gram601_run0 : Option (Grid 12) := box12112_31_gram601_run0Rows.map Grid.ofRows
private theorem box12112_31_gram601_run0_eq : (box12112_31_gram600_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_31_gram601_run0 := by decide +kernel

private theorem box12112_31_gram601_run : box12112_31_gram600_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_31_gram601_run0 :=
  box12112_31_gram601_run0_eq

def box12112_31_gram601 : Tree 12 := .close 3 0x829692868632
private theorem box12112_31_gram601_checked : box12112_31_gram601.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram600_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram601_run (by decide +kernel)

private def box12112_31_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram600_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_31_gram602_run0 : Option (Grid 12) := box12112_31_gram602_run0Rows.map Grid.ofRows
private theorem box12112_31_gram602_run0_eq : (box12112_31_gram600_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_31_gram602_run0 := by decide +kernel

private theorem box12112_31_gram602_run : box12112_31_gram600_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_31_gram602_run0 :=
  box12112_31_gram602_run0_eq

private def box12112_31_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram602_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram602_left : Option (Grid 12) := box12112_31_gram602_leftRows.map Grid.ofRows
private theorem box12112_31_gram602_left_eq : splitChild? row12112Orientation.signs box12112_31_gram602_run0 0 0 2 3 (85403165503199) false = box12112_31_gram602_left := by decide +kernel

private def box12112_31_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram602_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram602_right : Option (Grid 12) := box12112_31_gram602_rightRows.map Grid.ofRows
private theorem box12112_31_gram602_right_eq : splitChild? row12112Orientation.signs box12112_31_gram602_run0 0 0 2 3 (85403165503199) true = box12112_31_gram602_right := by decide +kernel

private def box12112_31_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram602_left.bind (run row12112Orientation.signs 25 0x6098809690869065869295826582927190719286918386739362763271327032503292719031728391839362813260322130))).map Grid.toRows)
private def box12112_31_gram603_run0 : Option (Grid 12) := box12112_31_gram603_run0Rows.map Grid.ofRows
private theorem box12112_31_gram603_run0_eq : (box12112_31_gram602_left.bind (run row12112Orientation.signs 25 0x6098809690869065869295826582927190719286918386739362763271327032503292719031728391839362813260322130)) = box12112_31_gram603_run0 := by decide +kernel

private theorem box12112_31_gram603_run : box12112_31_gram602_left.bind (run row12112Orientation.signs 25 0x6098809690869065869295826582927190719286918386739362763271327032503292719031728391839362813260322130) = box12112_31_gram603_run0 :=
  box12112_31_gram603_run0_eq

def box12112_31_gram603 : Tree 12 := .close 25 0x6098809690869065869295826582927190719286918386739362763271327032503292719031728391839362813260322130
private theorem box12112_31_gram603_checked : box12112_31_gram603.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram602_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram603_run (by decide +kernel)

private def box12112_31_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram602_right.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_31_gram604_run0 : Option (Grid 12) := box12112_31_gram604_run0Rows.map Grid.ofRows
private theorem box12112_31_gram604_run0_eq : (box12112_31_gram602_right.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_31_gram604_run0 := by decide +kernel

private theorem box12112_31_gram604_run : box12112_31_gram602_right.bind (run row12112Orientation.signs 2 0x82968632) = box12112_31_gram604_run0 :=
  box12112_31_gram604_run0_eq

def box12112_31_gram604 : Tree 12 := .close 2 0x82968632
private theorem box12112_31_gram604_checked : box12112_31_gram604.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram602_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram604_run (by decide +kernel)

def box12112_31_gram602 : Tree 12 := .split 1 0x9286 2 3 (85403165503199) box12112_31_gram603 box12112_31_gram604
private theorem box12112_31_gram602_checked : box12112_31_gram602.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram600_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram602_run box12112_31_gram602_left_eq box12112_31_gram602_right_eq box12112_31_gram603_checked box12112_31_gram604_checked

def box12112_31_gram600 : Tree 12 := .split 10 0x9271918393629271918393629271867372638632 2 8 (-108857933793625) box12112_31_gram601 box12112_31_gram602
private theorem box12112_31_gram600_checked : box12112_31_gram600.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram599_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram600_run box12112_31_gram600_left_eq box12112_31_gram600_right_eq box12112_31_gram601_checked box12112_31_gram602_checked

private def box12112_31_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram599_right.bind (run row12112Orientation.signs 5 0x93629271867372636132))).map Grid.toRows)
private def box12112_31_gram605_run0 : Option (Grid 12) := box12112_31_gram605_run0Rows.map Grid.ofRows
private theorem box12112_31_gram605_run0_eq : (box12112_31_gram599_right.bind (run row12112Orientation.signs 5 0x93629271867372636132)) = box12112_31_gram605_run0 := by decide +kernel

private theorem box12112_31_gram605_run : box12112_31_gram599_right.bind (run row12112Orientation.signs 5 0x93629271867372636132) = box12112_31_gram605_run0 :=
  box12112_31_gram605_run0_eq

private def box12112_31_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram605_run0 0 0 2 8 (-108857933793625) false).map Grid.toRows)
private def box12112_31_gram605_left : Option (Grid 12) := box12112_31_gram605_leftRows.map Grid.ofRows
private theorem box12112_31_gram605_left_eq : splitChild? row12112Orientation.signs box12112_31_gram605_run0 0 0 2 8 (-108857933793625) false = box12112_31_gram605_left := by decide +kernel

private def box12112_31_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram605_run0 0 0 2 8 (-108857933793625) true).map Grid.toRows)
private def box12112_31_gram605_right : Option (Grid 12) := box12112_31_gram605_rightRows.map Grid.ofRows
private theorem box12112_31_gram605_right_eq : splitChild? row12112Orientation.signs box12112_31_gram605_run0 0 0 2 8 (-108857933793625) true = box12112_31_gram605_right := by decide +kernel

private def box12112_31_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram605_left.bind (run row12112Orientation.signs 11 0x81969183816386929362927192867283918386328132))).map Grid.toRows)
private def box12112_31_gram606_run0 : Option (Grid 12) := box12112_31_gram606_run0Rows.map Grid.ofRows
private theorem box12112_31_gram606_run0_eq : (box12112_31_gram605_left.bind (run row12112Orientation.signs 11 0x81969183816386929362927192867283918386328132)) = box12112_31_gram606_run0 := by decide +kernel

private theorem box12112_31_gram606_run : box12112_31_gram605_left.bind (run row12112Orientation.signs 11 0x81969183816386929362927192867283918386328132) = box12112_31_gram606_run0 :=
  box12112_31_gram606_run0_eq

def box12112_31_gram606 : Tree 12 := .close 11 0x81969183816386929362927192867283918386328132
private theorem box12112_31_gram606_checked : box12112_31_gram606.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram605_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram606_run (by decide +kernel)

private theorem box12112_31_gram607_run : box12112_31_gram605_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram605_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram605_right

private def box12112_31_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram605_right 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram607_left : Option (Grid 12) := box12112_31_gram607_leftRows.map Grid.ofRows
private theorem box12112_31_gram607_left_eq : splitChild? row12112Orientation.signs box12112_31_gram605_right 0 0 2 3 (85403165503199) false = box12112_31_gram607_left := by decide +kernel

private def box12112_31_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram605_right 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram607_right : Option (Grid 12) := box12112_31_gram607_rightRows.map Grid.ofRows
private theorem box12112_31_gram607_right_eq : splitChild? row12112Orientation.signs box12112_31_gram605_right 0 0 2 3 (85403165503199) true = box12112_31_gram607_right := by decide +kernel

private def box12112_31_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram607_left.bind (run row12112Orientation.signs 29 0x86418690619881969086918390829362803284919271907192868063918286328132928686738173706390627632713272838632613260322130))).map Grid.toRows)
private def box12112_31_gram608_run0 : Option (Grid 12) := box12112_31_gram608_run0Rows.map Grid.ofRows
private theorem box12112_31_gram608_run0_eq : (box12112_31_gram607_left.bind (run row12112Orientation.signs 29 0x86418690619881969086918390829362803284919271907192868063918286328132928686738173706390627632713272838632613260322130)) = box12112_31_gram608_run0 := by decide +kernel

private theorem box12112_31_gram608_run : box12112_31_gram607_left.bind (run row12112Orientation.signs 29 0x86418690619881969086918390829362803284919271907192868063918286328132928686738173706390627632713272838632613260322130) = box12112_31_gram608_run0 :=
  box12112_31_gram608_run0_eq

def box12112_31_gram608 : Tree 12 := .close 29 0x86418690619881969086918390829362803284919271907192868063918286328132928686738173706390627632713272838632613260322130
private theorem box12112_31_gram608_checked : box12112_31_gram608.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram607_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram608_run (by decide +kernel)

private def box12112_31_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram607_right.bind (run row12112Orientation.signs 13 0x8196918381638692936292719286728391838632813261322130))).map Grid.toRows)
private def box12112_31_gram609_run0 : Option (Grid 12) := box12112_31_gram609_run0Rows.map Grid.ofRows
private theorem box12112_31_gram609_run0_eq : (box12112_31_gram607_right.bind (run row12112Orientation.signs 13 0x8196918381638692936292719286728391838632813261322130)) = box12112_31_gram609_run0 := by decide +kernel

private theorem box12112_31_gram609_run : box12112_31_gram607_right.bind (run row12112Orientation.signs 13 0x8196918381638692936292719286728391838632813261322130) = box12112_31_gram609_run0 :=
  box12112_31_gram609_run0_eq

def box12112_31_gram609 : Tree 12 := .close 13 0x8196918381638692936292719286728391838632813261322130
private theorem box12112_31_gram609_checked : box12112_31_gram609.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram607_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram609_run (by decide +kernel)

def box12112_31_gram607 : Tree 12 := .split 0 0x0 2 3 (85403165503199) box12112_31_gram608 box12112_31_gram609
private theorem box12112_31_gram607_checked : box12112_31_gram607.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram605_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram607_run box12112_31_gram607_left_eq box12112_31_gram607_right_eq box12112_31_gram608_checked box12112_31_gram609_checked

def box12112_31_gram605 : Tree 12 := .split 5 0x93629271867372636132 2 8 (-108857933793625) box12112_31_gram606 box12112_31_gram607
private theorem box12112_31_gram605_checked : box12112_31_gram605.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram599_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram605_run box12112_31_gram605_left_eq box12112_31_gram605_right_eq box12112_31_gram606_checked box12112_31_gram607_checked

def box12112_31_gram599 : Tree 12 := .split 3 0x728381322130 3 6 (-12912544200996) box12112_31_gram600 box12112_31_gram605
private theorem box12112_31_gram599_checked : box12112_31_gram599.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram581_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram599_run box12112_31_gram599_left_eq box12112_31_gram599_right_eq box12112_31_gram600_checked box12112_31_gram605_checked

def box12112_31_gram581 : Tree 12 := .split 0 0x0 2 3 (77549299592455) box12112_31_gram582 box12112_31_gram599
private theorem box12112_31_gram581_checked : box12112_31_gram581.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram580_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram581_run box12112_31_gram581_left_eq box12112_31_gram581_right_eq box12112_31_gram582_checked box12112_31_gram599_checked

private def box12112_31_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram580_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_31_gram610_run0 : Option (Grid 12) := box12112_31_gram610_run0Rows.map Grid.ofRows
private theorem box12112_31_gram610_run0_eq : (box12112_31_gram580_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_31_gram610_run0 := by decide +kernel

private theorem box12112_31_gram610_run : box12112_31_gram580_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_31_gram610_run0 :=
  box12112_31_gram610_run0_eq

private def box12112_31_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram610_run0 0 0 2 3 (77549299592455) false).map Grid.toRows)
private def box12112_31_gram610_left : Option (Grid 12) := box12112_31_gram610_leftRows.map Grid.ofRows
private theorem box12112_31_gram610_left_eq : splitChild? row12112Orientation.signs box12112_31_gram610_run0 0 0 2 3 (77549299592455) false = box12112_31_gram610_left := by decide +kernel

private def box12112_31_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram610_run0 0 0 2 3 (77549299592455) true).map Grid.toRows)
private def box12112_31_gram610_right : Option (Grid 12) := box12112_31_gram610_rightRows.map Grid.ofRows
private theorem box12112_31_gram610_right_eq : splitChild? row12112Orientation.signs box12112_31_gram610_run0 0 0 2 3 (77549299592455) true = box12112_31_gram610_right := by decide +kernel

private def box12112_31_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram610_left.bind (run row12112Orientation.signs 6 0x421051628652653261322130))).map Grid.toRows)
private def box12112_31_gram611_run0 : Option (Grid 12) := box12112_31_gram611_run0Rows.map Grid.ofRows
private theorem box12112_31_gram611_run0_eq : (box12112_31_gram610_left.bind (run row12112Orientation.signs 6 0x421051628652653261322130)) = box12112_31_gram611_run0 := by decide +kernel

private theorem box12112_31_gram611_run : box12112_31_gram610_left.bind (run row12112Orientation.signs 6 0x421051628652653261322130) = box12112_31_gram611_run0 :=
  box12112_31_gram611_run0_eq

private def box12112_31_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram611_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram611_left : Option (Grid 12) := box12112_31_gram611_leftRows.map Grid.ofRows
private theorem box12112_31_gram611_left_eq : splitChild? row12112Orientation.signs box12112_31_gram611_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram611_left := by decide +kernel

private def box12112_31_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram611_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram611_right : Option (Grid 12) := box12112_31_gram611_rightRows.map Grid.ofRows
private theorem box12112_31_gram611_right_eq : splitChild? row12112Orientation.signs box12112_31_gram611_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram611_right := by decide +kernel

private theorem box12112_31_gram612_run : box12112_31_gram611_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram611_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram611_left

private def box12112_31_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram611_left 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram612_left : Option (Grid 12) := box12112_31_gram612_leftRows.map Grid.ofRows
private theorem box12112_31_gram612_left_eq : splitChild? row12112Orientation.signs box12112_31_gram611_left 0 0 2 8 (-86448839603444) false = box12112_31_gram612_left := by decide +kernel

private def box12112_31_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram611_left 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram612_right : Option (Grid 12) := box12112_31_gram612_rightRows.map Grid.ofRows
private theorem box12112_31_gram612_right_eq : splitChild? row12112Orientation.signs box12112_31_gram611_left 0 0 2 8 (-86448839603444) true = box12112_31_gram612_right := by decide +kernel

private theorem box12112_31_gram613_run : box12112_31_gram612_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram612_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram612_left

private def box12112_31_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram612_left 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram613_left : Option (Grid 12) := box12112_31_gram613_leftRows.map Grid.ofRows
private theorem box12112_31_gram613_left_eq : splitChild? row12112Orientation.signs box12112_31_gram612_left 0 0 2 3 (69695433681711) false = box12112_31_gram613_left := by decide +kernel

private def box12112_31_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram612_left 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram613_right : Option (Grid 12) := box12112_31_gram613_rightRows.map Grid.ofRows
private theorem box12112_31_gram613_right_eq : splitChild? row12112Orientation.signs box12112_31_gram612_left 0 0 2 3 (69695433681711) true = box12112_31_gram613_right := by decide +kernel

private def box12112_31_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram613_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130))).map Grid.toRows)
private def box12112_31_gram614_run0 : Option (Grid 12) := box12112_31_gram614_run0Rows.map Grid.ofRows
private theorem box12112_31_gram614_run0_eq : (box12112_31_gram613_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130)) = box12112_31_gram614_run0 := by decide +kernel

private theorem box12112_31_gram614_run : box12112_31_gram613_left.bind (run row12112Orientation.signs 10 0x6194918464839182438184618632813261322130) = box12112_31_gram614_run0 :=
  box12112_31_gram614_run0_eq

def box12112_31_gram614 : Tree 12 := .close 10 0x6194918464839182438184618632813261322130
private theorem box12112_31_gram614_checked : box12112_31_gram614.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram613_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram614_run (by decide +kernel)

private def box12112_31_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram613_right.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130))).map Grid.toRows)
private def box12112_31_gram615_run0 : Option (Grid 12) := box12112_31_gram615_run0Rows.map Grid.ofRows
private theorem box12112_31_gram615_run0_eq : (box12112_31_gram613_right.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130)) = box12112_31_gram615_run0 := by decide +kernel

private theorem box12112_31_gram615_run : box12112_31_gram613_right.bind (run row12112Orientation.signs 12 0x619491846483845391824381846153828632813261322130) = box12112_31_gram615_run0 :=
  box12112_31_gram615_run0_eq

def box12112_31_gram615 : Tree 12 := .close 12 0x619491846483845391824381846153828632813261322130
private theorem box12112_31_gram615_checked : box12112_31_gram615.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram613_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram615_run (by decide +kernel)

def box12112_31_gram613 : Tree 12 := .split 0 0x0 2 3 (69695433681711) box12112_31_gram614 box12112_31_gram615
private theorem box12112_31_gram613_checked : box12112_31_gram613.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram612_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram613_run box12112_31_gram613_left_eq box12112_31_gram613_right_eq box12112_31_gram614_checked box12112_31_gram615_checked

private def box12112_31_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram612_right.bind (run row12112Orientation.signs 5 0x82418431432142858132))).map Grid.toRows)
private def box12112_31_gram616_run0 : Option (Grid 12) := box12112_31_gram616_run0Rows.map Grid.ofRows
private theorem box12112_31_gram616_run0_eq : (box12112_31_gram612_right.bind (run row12112Orientation.signs 5 0x82418431432142858132)) = box12112_31_gram616_run0 := by decide +kernel

private theorem box12112_31_gram616_run : box12112_31_gram612_right.bind (run row12112Orientation.signs 5 0x82418431432142858132) = box12112_31_gram616_run0 :=
  box12112_31_gram616_run0_eq

def box12112_31_gram616 : Tree 12 := .close 5 0x82418431432142858132
private theorem box12112_31_gram616_checked : box12112_31_gram616.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram612_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram616_run (by decide +kernel)

def box12112_31_gram612 : Tree 12 := .split 0 0x0 2 8 (-86448839603444) box12112_31_gram613 box12112_31_gram616
private theorem box12112_31_gram612_checked : box12112_31_gram612.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram611_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram612_run box12112_31_gram612_left_eq box12112_31_gram612_right_eq box12112_31_gram613_checked box12112_31_gram616_checked

private def box12112_31_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram611_right.bind (run row12112Orientation.signs 3 0x816386326132))).map Grid.toRows)
private def box12112_31_gram617_run0 : Option (Grid 12) := box12112_31_gram617_run0Rows.map Grid.ofRows
private theorem box12112_31_gram617_run0_eq : (box12112_31_gram611_right.bind (run row12112Orientation.signs 3 0x816386326132)) = box12112_31_gram617_run0 := by decide +kernel

private theorem box12112_31_gram617_run : box12112_31_gram611_right.bind (run row12112Orientation.signs 3 0x816386326132) = box12112_31_gram617_run0 :=
  box12112_31_gram617_run0_eq

private def box12112_31_gram617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram617_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram617_left : Option (Grid 12) := box12112_31_gram617_leftRows.map Grid.ofRows
private theorem box12112_31_gram617_left_eq : splitChild? row12112Orientation.signs box12112_31_gram617_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram617_left := by decide +kernel

private def box12112_31_gram617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram617_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram617_right : Option (Grid 12) := box12112_31_gram617_rightRows.map Grid.ofRows
private theorem box12112_31_gram617_right_eq : splitChild? row12112Orientation.signs box12112_31_gram617_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram617_right := by decide +kernel

private def box12112_31_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram617_left.bind (run row12112Orientation.signs 3 0x549695866582))).map Grid.toRows)
private def box12112_31_gram618_run0 : Option (Grid 12) := box12112_31_gram618_run0Rows.map Grid.ofRows
private theorem box12112_31_gram618_run0_eq : (box12112_31_gram617_left.bind (run row12112Orientation.signs 3 0x549695866582)) = box12112_31_gram618_run0 := by decide +kernel

private theorem box12112_31_gram618_run : box12112_31_gram617_left.bind (run row12112Orientation.signs 3 0x549695866582) = box12112_31_gram618_run0 :=
  box12112_31_gram618_run0_eq

private def box12112_31_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram618_run0 0 0 2 3 (69695433681711) false).map Grid.toRows)
private def box12112_31_gram618_left : Option (Grid 12) := box12112_31_gram618_leftRows.map Grid.ofRows
private theorem box12112_31_gram618_left_eq : splitChild? row12112Orientation.signs box12112_31_gram618_run0 0 0 2 3 (69695433681711) false = box12112_31_gram618_left := by decide +kernel

private def box12112_31_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram618_run0 0 0 2 3 (69695433681711) true).map Grid.toRows)
private def box12112_31_gram618_right : Option (Grid 12) := box12112_31_gram618_rightRows.map Grid.ofRows
private theorem box12112_31_gram618_right_eq : splitChild? row12112Orientation.signs box12112_31_gram618_run0 0 0 2 3 (69695433681711) true = box12112_31_gram618_right := by decide +kernel

private def box12112_31_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram618_left.bind (run row12112Orientation.signs 15 0x854242818461425154969586846565825182863265328132613251322130))).map Grid.toRows)
private def box12112_31_gram619_run0 : Option (Grid 12) := box12112_31_gram619_run0Rows.map Grid.ofRows
private theorem box12112_31_gram619_run0_eq : (box12112_31_gram618_left.bind (run row12112Orientation.signs 15 0x854242818461425154969586846565825182863265328132613251322130)) = box12112_31_gram619_run0 := by decide +kernel

private theorem box12112_31_gram619_run : box12112_31_gram618_left.bind (run row12112Orientation.signs 15 0x854242818461425154969586846565825182863265328132613251322130) = box12112_31_gram619_run0 :=
  box12112_31_gram619_run0_eq

def box12112_31_gram619 : Tree 12 := .close 15 0x854242818461425154969586846565825182863265328132613251322130
private theorem box12112_31_gram619_checked : box12112_31_gram619.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram618_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram619_run (by decide +kernel)

private def box12112_31_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram618_right.bind (run row12112Orientation.signs 9 0x619491846483918243818461813261322130))).map Grid.toRows)
private def box12112_31_gram620_run0 : Option (Grid 12) := box12112_31_gram620_run0Rows.map Grid.ofRows
private theorem box12112_31_gram620_run0_eq : (box12112_31_gram618_right.bind (run row12112Orientation.signs 9 0x619491846483918243818461813261322130)) = box12112_31_gram620_run0 := by decide +kernel

private theorem box12112_31_gram620_run : box12112_31_gram618_right.bind (run row12112Orientation.signs 9 0x619491846483918243818461813261322130) = box12112_31_gram620_run0 :=
  box12112_31_gram620_run0_eq

def box12112_31_gram620 : Tree 12 := .close 9 0x619491846483918243818461813261322130
private theorem box12112_31_gram620_checked : box12112_31_gram620.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram618_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram620_run (by decide +kernel)

def box12112_31_gram618 : Tree 12 := .split 3 0x549695866582 2 3 (69695433681711) box12112_31_gram619 box12112_31_gram620
private theorem box12112_31_gram618_checked : box12112_31_gram618.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram617_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram618_run box12112_31_gram618_left_eq box12112_31_gram618_right_eq box12112_31_gram619_checked box12112_31_gram620_checked

private def box12112_31_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram617_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_31_gram621_run0 : Option (Grid 12) := box12112_31_gram621_run0Rows.map Grid.ofRows
private theorem box12112_31_gram621_run0_eq : (box12112_31_gram617_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_31_gram621_run0 := by decide +kernel

private theorem box12112_31_gram621_run : box12112_31_gram617_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_31_gram621_run0 :=
  box12112_31_gram621_run0_eq

def box12112_31_gram621 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_31_gram621_checked : box12112_31_gram621.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram617_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram621_run (by decide +kernel)

def box12112_31_gram617 : Tree 12 := .split 3 0x816386326132 2 8 (-86448839603444) box12112_31_gram618 box12112_31_gram621
private theorem box12112_31_gram617_checked : box12112_31_gram617.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram611_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram617_run box12112_31_gram617_left_eq box12112_31_gram617_right_eq box12112_31_gram618_checked box12112_31_gram621_checked

def box12112_31_gram611 : Tree 12 := .split 6 0x421051628652653261322130 3 6 (-12912544200996) box12112_31_gram612 box12112_31_gram617
private theorem box12112_31_gram611_checked : box12112_31_gram611.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram610_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram611_run box12112_31_gram611_left_eq box12112_31_gram611_right_eq box12112_31_gram612_checked box12112_31_gram617_checked

private def box12112_31_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram610_right.bind (run row12112Orientation.signs 10 0x8173763271325120421072837263506365322130))).map Grid.toRows)
private def box12112_31_gram622_run0 : Option (Grid 12) := box12112_31_gram622_run0Rows.map Grid.ofRows
private theorem box12112_31_gram622_run0_eq : (box12112_31_gram610_right.bind (run row12112Orientation.signs 10 0x8173763271325120421072837263506365322130)) = box12112_31_gram622_run0 := by decide +kernel

private theorem box12112_31_gram622_run : box12112_31_gram610_right.bind (run row12112Orientation.signs 10 0x8173763271325120421072837263506365322130) = box12112_31_gram622_run0 :=
  box12112_31_gram622_run0_eq

private def box12112_31_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram622_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram622_left : Option (Grid 12) := box12112_31_gram622_leftRows.map Grid.ofRows
private theorem box12112_31_gram622_left_eq : splitChild? row12112Orientation.signs box12112_31_gram622_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram622_left := by decide +kernel

private def box12112_31_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram622_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram622_right : Option (Grid 12) := box12112_31_gram622_rightRows.map Grid.ofRows
private theorem box12112_31_gram622_right_eq : splitChild? row12112Orientation.signs box12112_31_gram622_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram622_right := by decide +kernel

private def box12112_31_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram622_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_31_gram623_run0 : Option (Grid 12) := box12112_31_gram623_run0Rows.map Grid.ofRows
private theorem box12112_31_gram623_run0_eq : (box12112_31_gram622_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_31_gram623_run0 := by decide +kernel

private theorem box12112_31_gram623_run : box12112_31_gram622_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_31_gram623_run0 :=
  box12112_31_gram623_run0_eq

private def box12112_31_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram623_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram623_left : Option (Grid 12) := box12112_31_gram623_leftRows.map Grid.ofRows
private theorem box12112_31_gram623_left_eq : splitChild? row12112Orientation.signs box12112_31_gram623_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram623_left := by decide +kernel

private def box12112_31_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram623_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram623_right : Option (Grid 12) := box12112_31_gram623_rightRows.map Grid.ofRows
private theorem box12112_31_gram623_right_eq : splitChild? row12112Orientation.signs box12112_31_gram623_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram623_right := by decide +kernel

private def box12112_31_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram623_left.bind (run row12112Orientation.signs 3 0x928653828632))).map Grid.toRows)
private def box12112_31_gram624_run0 : Option (Grid 12) := box12112_31_gram624_run0Rows.map Grid.ofRows
private theorem box12112_31_gram624_run0_eq : (box12112_31_gram623_left.bind (run row12112Orientation.signs 3 0x928653828632)) = box12112_31_gram624_run0 := by decide +kernel

private theorem box12112_31_gram624_run : box12112_31_gram623_left.bind (run row12112Orientation.signs 3 0x928653828632) = box12112_31_gram624_run0 :=
  box12112_31_gram624_run0_eq

private def box12112_31_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram624_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram624_left : Option (Grid 12) := box12112_31_gram624_leftRows.map Grid.ofRows
private theorem box12112_31_gram624_left_eq : splitChild? row12112Orientation.signs box12112_31_gram624_run0 0 0 2 3 (85403165503199) false = box12112_31_gram624_left := by decide +kernel

private def box12112_31_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram624_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram624_right : Option (Grid 12) := box12112_31_gram624_rightRows.map Grid.ofRows
private theorem box12112_31_gram624_right_eq : splitChild? row12112Orientation.signs box12112_31_gram624_run0 0 0 2 3 (85403165503199) true = box12112_31_gram624_right := by decide +kernel

private def box12112_31_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram624_left.bind (run row12112Orientation.signs 30 0x215442635143548284624362439164814281425164805496918295629362653284919271928672835382918251828632813261325132803260322130))).map Grid.toRows)
private def box12112_31_gram625_run0 : Option (Grid 12) := box12112_31_gram625_run0Rows.map Grid.ofRows
private theorem box12112_31_gram625_run0_eq : (box12112_31_gram624_left.bind (run row12112Orientation.signs 30 0x215442635143548284624362439164814281425164805496918295629362653284919271928672835382918251828632813261325132803260322130)) = box12112_31_gram625_run0 := by decide +kernel

private theorem box12112_31_gram625_run : box12112_31_gram624_left.bind (run row12112Orientation.signs 30 0x215442635143548284624362439164814281425164805496918295629362653284919271928672835382918251828632813261325132803260322130) = box12112_31_gram625_run0 :=
  box12112_31_gram625_run0_eq

def box12112_31_gram625 : Tree 12 := .close 30 0x215442635143548284624362439164814281425164805496918295629362653284919271928672835382918251828632813261325132803260322130
private theorem box12112_31_gram625_checked : box12112_31_gram625.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram624_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram625_run (by decide +kernel)

private def box12112_31_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram624_right.bind (run row12112Orientation.signs 16 0x9862927186418431432143104210619892867283918286328132613240212130))).map Grid.toRows)
private def box12112_31_gram626_run0 : Option (Grid 12) := box12112_31_gram626_run0Rows.map Grid.ofRows
private theorem box12112_31_gram626_run0_eq : (box12112_31_gram624_right.bind (run row12112Orientation.signs 16 0x9862927186418431432143104210619892867283918286328132613240212130)) = box12112_31_gram626_run0 := by decide +kernel

private theorem box12112_31_gram626_run : box12112_31_gram624_right.bind (run row12112Orientation.signs 16 0x9862927186418431432143104210619892867283918286328132613240212130) = box12112_31_gram626_run0 :=
  box12112_31_gram626_run0_eq

def box12112_31_gram626 : Tree 12 := .close 16 0x9862927186418431432143104210619892867283918286328132613240212130
private theorem box12112_31_gram626_checked : box12112_31_gram626.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram624_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram626_run (by decide +kernel)

def box12112_31_gram624 : Tree 12 := .split 3 0x928653828632 2 3 (85403165503199) box12112_31_gram625 box12112_31_gram626
private theorem box12112_31_gram624_checked : box12112_31_gram624.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram623_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram624_run box12112_31_gram624_left_eq box12112_31_gram624_right_eq box12112_31_gram625_checked box12112_31_gram626_checked

private def box12112_31_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram623_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_31_gram627_run0 : Option (Grid 12) := box12112_31_gram627_run0Rows.map Grid.ofRows
private theorem box12112_31_gram627_run0_eq : (box12112_31_gram623_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_31_gram627_run0 := by decide +kernel

private theorem box12112_31_gram627_run : box12112_31_gram623_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_31_gram627_run0 :=
  box12112_31_gram627_run0_eq

private def box12112_31_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram627_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram627_left : Option (Grid 12) := box12112_31_gram627_leftRows.map Grid.ofRows
private theorem box12112_31_gram627_left_eq : splitChild? row12112Orientation.signs box12112_31_gram627_run0 0 0 2 3 (85403165503199) false = box12112_31_gram627_left := by decide +kernel

private def box12112_31_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram627_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram627_right : Option (Grid 12) := box12112_31_gram627_rightRows.map Grid.ofRows
private theorem box12112_31_gram627_right_eq : splitChild? row12112Orientation.signs box12112_31_gram627_run0 0 0 2 3 (85403165503199) true = box12112_31_gram627_right := by decide +kernel

private def box12112_31_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram627_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram628_run0 : Option (Grid 12) := box12112_31_gram628_run0Rows.map Grid.ofRows
private theorem box12112_31_gram628_run0_eq : (box12112_31_gram627_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram628_run0 := by decide +kernel

private theorem box12112_31_gram628_run : box12112_31_gram627_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram628_run0 :=
  box12112_31_gram628_run0_eq

def box12112_31_gram628 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram628_checked : box12112_31_gram628.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram627_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram628_run (by decide +kernel)

private def box12112_31_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram627_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram629_run0 : Option (Grid 12) := box12112_31_gram629_run0Rows.map Grid.ofRows
private theorem box12112_31_gram629_run0_eq : (box12112_31_gram627_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram629_run0 := by decide +kernel

private theorem box12112_31_gram629_run : box12112_31_gram627_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram629_run0 :=
  box12112_31_gram629_run0_eq

def box12112_31_gram629 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram629_checked : box12112_31_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram627_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram629_run (by decide +kernel)

def box12112_31_gram627 : Tree 12 := .split 2 0x42858132 2 3 (85403165503199) box12112_31_gram628 box12112_31_gram629
private theorem box12112_31_gram627_checked : box12112_31_gram627.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram623_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram627_run box12112_31_gram627_left_eq box12112_31_gram627_right_eq box12112_31_gram628_checked box12112_31_gram629_checked

def box12112_31_gram623 : Tree 12 := .split 1 0x8673 2 8 (-86448839603444) box12112_31_gram624 box12112_31_gram627
private theorem box12112_31_gram623_checked : box12112_31_gram623.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram622_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram623_run box12112_31_gram623_left_eq box12112_31_gram623_right_eq box12112_31_gram624_checked box12112_31_gram627_checked

private def box12112_31_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram622_right.bind (run row12112Orientation.signs 3 0xb1628673b263))).map Grid.toRows)
private def box12112_31_gram630_run0 : Option (Grid 12) := box12112_31_gram630_run0Rows.map Grid.ofRows
private theorem box12112_31_gram630_run0_eq : (box12112_31_gram622_right.bind (run row12112Orientation.signs 3 0xb1628673b263)) = box12112_31_gram630_run0 := by decide +kernel

private theorem box12112_31_gram630_run : box12112_31_gram622_right.bind (run row12112Orientation.signs 3 0xb1628673b263) = box12112_31_gram630_run0 :=
  box12112_31_gram630_run0_eq

private def box12112_31_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram630_run0 0 0 2 8 (-86448839603444) false).map Grid.toRows)
private def box12112_31_gram630_left : Option (Grid 12) := box12112_31_gram630_leftRows.map Grid.ofRows
private theorem box12112_31_gram630_left_eq : splitChild? row12112Orientation.signs box12112_31_gram630_run0 0 0 2 8 (-86448839603444) false = box12112_31_gram630_left := by decide +kernel

private def box12112_31_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram630_run0 0 0 2 8 (-86448839603444) true).map Grid.toRows)
private def box12112_31_gram630_right : Option (Grid 12) := box12112_31_gram630_rightRows.map Grid.ofRows
private theorem box12112_31_gram630_right_eq : splitChild? row12112Orientation.signs box12112_31_gram630_run0 0 0 2 8 (-86448839603444) true = box12112_31_gram630_right := by decide +kernel

private def box12112_31_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram630_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3767683728353828632))).map Grid.toRows)
private def box12112_31_gram631_run0 : Option (Grid 12) := box12112_31_gram631_run0Rows.map Grid.ofRows
private theorem box12112_31_gram631_run0_eq : (box12112_31_gram630_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3767683728353828632)) = box12112_31_gram631_run0 := by decide +kernel

private theorem box12112_31_gram631_run : box12112_31_gram630_left.bind (run row12112Orientation.signs 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3767683728353828632) = box12112_31_gram631_run0 :=
  box12112_31_gram631_run0_eq

private def box12112_31_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram631_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram631_left : Option (Grid 12) := box12112_31_gram631_leftRows.map Grid.ofRows
private theorem box12112_31_gram631_left_eq : splitChild? row12112Orientation.signs box12112_31_gram631_run0 0 0 2 3 (85403165503199) false = box12112_31_gram631_left := by decide +kernel

private def box12112_31_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram631_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram631_right : Option (Grid 12) := box12112_31_gram631_rightRows.map Grid.ofRows
private theorem box12112_31_gram631_right_eq : splitChild? row12112Orientation.signs box12112_31_gram631_run0 0 0 2 3 (85403165503199) true = box12112_31_gram631_right := by decide +kernel

private def box12112_31_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram631_left.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b372b321b1a5a194b563b263a9829182b372b172653271329271a25192867283b263538291825182b3728632813251322130))).map Grid.toRows)
private def box12112_31_gram632_run0 : Option (Grid 12) := box12112_31_gram632_run0Rows.map Grid.ofRows
private theorem box12112_31_gram632_run0_eq : (box12112_31_gram631_left.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b372b321b1a5a194b563b263a9829182b372b172653271329271a25192867283b263538291825182b3728632813251322130)) = box12112_31_gram632_run0 := by decide +kernel

private theorem box12112_31_gram632_run : box12112_31_gram631_left.bind (run row12112Orientation.signs 29 0x21b7b1a5b563b263b372b321b1a5a194b563b263a9829182b372b172653271329271a25192867283b263538291825182b3728632813251322130) = box12112_31_gram632_run0 :=
  box12112_31_gram632_run0_eq

def box12112_31_gram632 : Tree 12 := .close 29 0x21b7b1a5b563b263b372b321b1a5a194b563b263a9829182b372b172653271329271a25192867283b263538291825182b3728632813251322130
private theorem box12112_31_gram632_checked : box12112_31_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram632_run (by decide +kernel)

private def box12112_31_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram631_right.bind (run row12112Orientation.signs 12 0x619464839182917284314321431042108132613240212130))).map Grid.toRows)
private def box12112_31_gram633_run0 : Option (Grid 12) := box12112_31_gram633_run0Rows.map Grid.ofRows
private theorem box12112_31_gram633_run0_eq : (box12112_31_gram631_right.bind (run row12112Orientation.signs 12 0x619464839182917284314321431042108132613240212130)) = box12112_31_gram633_run0 := by decide +kernel

private theorem box12112_31_gram633_run : box12112_31_gram631_right.bind (run row12112Orientation.signs 12 0x619464839182917284314321431042108132613240212130) = box12112_31_gram633_run0 :=
  box12112_31_gram633_run0_eq

def box12112_31_gram633 : Tree 12 := .close 12 0x619464839182917284314321431042108132613240212130
private theorem box12112_31_gram633_checked : box12112_31_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram631_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram633_run (by decide +kernel)

def box12112_31_gram631 : Tree 12 := .split 20 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3767683728353828632 2 3 (85403165503199) box12112_31_gram632 box12112_31_gram633
private theorem box12112_31_gram631_checked : box12112_31_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram631_run box12112_31_gram631_left_eq box12112_31_gram631_right_eq box12112_31_gram632_checked box12112_31_gram633_checked

private def box12112_31_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram630_right.bind (run row12112Orientation.signs 2 0x42858132))).map Grid.toRows)
private def box12112_31_gram634_run0 : Option (Grid 12) := box12112_31_gram634_run0Rows.map Grid.ofRows
private theorem box12112_31_gram634_run0_eq : (box12112_31_gram630_right.bind (run row12112Orientation.signs 2 0x42858132)) = box12112_31_gram634_run0 := by decide +kernel

private theorem box12112_31_gram634_run : box12112_31_gram630_right.bind (run row12112Orientation.signs 2 0x42858132) = box12112_31_gram634_run0 :=
  box12112_31_gram634_run0_eq

private def box12112_31_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram634_run0 0 0 2 3 (85403165503199) false).map Grid.toRows)
private def box12112_31_gram634_left : Option (Grid 12) := box12112_31_gram634_leftRows.map Grid.ofRows
private theorem box12112_31_gram634_left_eq : splitChild? row12112Orientation.signs box12112_31_gram634_run0 0 0 2 3 (85403165503199) false = box12112_31_gram634_left := by decide +kernel

private def box12112_31_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram634_run0 0 0 2 3 (85403165503199) true).map Grid.toRows)
private def box12112_31_gram634_right : Option (Grid 12) := box12112_31_gram634_rightRows.map Grid.ofRows
private theorem box12112_31_gram634_right_eq : splitChild? row12112Orientation.signs box12112_31_gram634_run0 0 0 2 3 (85403165503199) true = box12112_31_gram634_right := by decide +kernel

private def box12112_31_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram634_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram635_run0 : Option (Grid 12) := box12112_31_gram635_run0Rows.map Grid.ofRows
private theorem box12112_31_gram635_run0_eq : (box12112_31_gram634_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram635_run0 := by decide +kernel

private theorem box12112_31_gram635_run : box12112_31_gram634_left.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram635_run0 :=
  box12112_31_gram635_run0_eq

def box12112_31_gram635 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram635_checked : box12112_31_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram634_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram635_run (by decide +kernel)

private def box12112_31_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram634_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130))).map Grid.toRows)
private def box12112_31_gram636_run0 : Option (Grid 12) := box12112_31_gram636_run0Rows.map Grid.ofRows
private theorem box12112_31_gram636_run0_eq : (box12112_31_gram634_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130)) = box12112_31_gram636_run0 := by decide +kernel

private theorem box12112_31_gram636_run : box12112_31_gram634_right.bind (run row12112Orientation.signs 7 0x8041843140318421432140212130) = box12112_31_gram636_run0 :=
  box12112_31_gram636_run0_eq

def box12112_31_gram636 : Tree 12 := .close 7 0x8041843140318421432140212130
private theorem box12112_31_gram636_checked : box12112_31_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram634_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram636_run (by decide +kernel)

def box12112_31_gram634 : Tree 12 := .split 2 0x42858132 2 3 (85403165503199) box12112_31_gram635 box12112_31_gram636
private theorem box12112_31_gram634_checked : box12112_31_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram630_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram634_run box12112_31_gram634_left_eq box12112_31_gram634_right_eq box12112_31_gram635_checked box12112_31_gram636_checked

def box12112_31_gram630 : Tree 12 := .split 3 0xb1628673b263 2 8 (-86448839603444) box12112_31_gram631 box12112_31_gram634
private theorem box12112_31_gram630_checked : box12112_31_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram622_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram630_run box12112_31_gram630_left_eq box12112_31_gram630_right_eq box12112_31_gram631_checked box12112_31_gram634_checked

def box12112_31_gram622 : Tree 12 := .split 10 0x8173763271325120421072837263506365322130 3 6 (-12912544200996) box12112_31_gram623 box12112_31_gram630
private theorem box12112_31_gram622_checked : box12112_31_gram622.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram610_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram622_run box12112_31_gram622_left_eq box12112_31_gram622_right_eq box12112_31_gram623_checked box12112_31_gram630_checked

def box12112_31_gram610 : Tree 12 := .split 1 0x4285 2 3 (77549299592455) box12112_31_gram611 box12112_31_gram622
private theorem box12112_31_gram610_checked : box12112_31_gram610.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram580_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram610_run box12112_31_gram610_left_eq box12112_31_gram610_right_eq box12112_31_gram611_checked box12112_31_gram622_checked

def box12112_31_gram580 : Tree 12 := .split 0 0x0 2 8 (-97653386698534) box12112_31_gram581 box12112_31_gram610
theorem box12112_31_gram580_checked : box12112_31_gram580.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram579_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram580_run box12112_31_gram580_left_eq box12112_31_gram580_right_eq box12112_31_gram581_checked box12112_31_gram610_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
