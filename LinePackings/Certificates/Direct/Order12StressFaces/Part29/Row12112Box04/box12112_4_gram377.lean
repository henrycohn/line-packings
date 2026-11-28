module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box04.Bounds

/-! # Gram checks for row 12112 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_4_gram377_run : box12112_4_gram267_right.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram267_right :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram267_right

private def box12112_4_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram267_right 0 0 2 3 (82416647891463) false).map Grid.toRows)
private def box12112_4_gram377_left : Option (Grid 12) := box12112_4_gram377_leftRows.map Grid.ofRows
private theorem box12112_4_gram377_left_eq : splitChild? row12112Orientation.signs box12112_4_gram267_right 0 0 2 3 (82416647891463) false = box12112_4_gram377_left := by decide +kernel

private def box12112_4_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram267_right 0 0 2 3 (82416647891463) true).map Grid.toRows)
private def box12112_4_gram377_right : Option (Grid 12) := box12112_4_gram377_rightRows.map Grid.ofRows
private theorem box12112_4_gram377_right_eq : splitChild? row12112Orientation.signs box12112_4_gram267_right 0 0 2 3 (82416647891463) true = box12112_4_gram377_right := by decide +kernel

private theorem box12112_4_gram378_run : box12112_4_gram377_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram377_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram377_left

private def box12112_4_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram377_left 0 0 3 6 (59469459804884) false).map Grid.toRows)
private def box12112_4_gram378_left : Option (Grid 12) := box12112_4_gram378_leftRows.map Grid.ofRows
private theorem box12112_4_gram378_left_eq : splitChild? row12112Orientation.signs box12112_4_gram377_left 0 0 3 6 (59469459804884) false = box12112_4_gram378_left := by decide +kernel

private def box12112_4_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram377_left 0 0 3 6 (59469459804884) true).map Grid.toRows)
private def box12112_4_gram378_right : Option (Grid 12) := box12112_4_gram378_rightRows.map Grid.ofRows
private theorem box12112_4_gram378_right_eq : splitChild? row12112Orientation.signs box12112_4_gram377_left 0 0 3 6 (59469459804884) true = box12112_4_gram378_right := by decide +kernel

private def box12112_4_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram378_left.bind (run row12112Orientation.signs 3 0x613065326032))).map Grid.toRows)
private def box12112_4_gram379_run0 : Option (Grid 12) := box12112_4_gram379_run0Rows.map Grid.ofRows
private theorem box12112_4_gram379_run0_eq : (box12112_4_gram378_left.bind (run row12112Orientation.signs 3 0x613065326032)) = box12112_4_gram379_run0 := by decide +kernel

private theorem box12112_4_gram379_run : box12112_4_gram378_left.bind (run row12112Orientation.signs 3 0x613065326032) = box12112_4_gram379_run0 :=
  box12112_4_gram379_run0_eq

private def box12112_4_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram379_run0 0 0 2 8 (-64400577118843) false).map Grid.toRows)
private def box12112_4_gram379_left : Option (Grid 12) := box12112_4_gram379_leftRows.map Grid.ofRows
private theorem box12112_4_gram379_left_eq : splitChild? row12112Orientation.signs box12112_4_gram379_run0 0 0 2 8 (-64400577118843) false = box12112_4_gram379_left := by decide +kernel

private def box12112_4_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram379_run0 0 0 2 8 (-64400577118843) true).map Grid.toRows)
private def box12112_4_gram379_right : Option (Grid 12) := box12112_4_gram379_rightRows.map Grid.ofRows
private theorem box12112_4_gram379_right_eq : splitChild? row12112Orientation.signs box12112_4_gram379_run0 0 0 2 8 (-64400577118843) true = box12112_4_gram379_right := by decide +kernel

private theorem box12112_4_gram380_run : box12112_4_gram379_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram379_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram379_left

private def box12112_4_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram379_left 0 0 2 3 (49085088907674) false).map Grid.toRows)
private def box12112_4_gram380_left : Option (Grid 12) := box12112_4_gram380_leftRows.map Grid.ofRows
private theorem box12112_4_gram380_left_eq : splitChild? row12112Orientation.signs box12112_4_gram379_left 0 0 2 3 (49085088907674) false = box12112_4_gram380_left := by decide +kernel

private def box12112_4_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram379_left 0 0 2 3 (49085088907674) true).map Grid.toRows)
private def box12112_4_gram380_right : Option (Grid 12) := box12112_4_gram380_rightRows.map Grid.ofRows
private theorem box12112_4_gram380_right_eq : splitChild? row12112Orientation.signs box12112_4_gram379_left 0 0 2 3 (49085088907674) true = box12112_4_gram380_right := by decide +kernel

private def box12112_4_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram380_left.bind (run row12112Orientation.signs 8 0x76b376838632b3767683638286526532))).map Grid.toRows)
private def box12112_4_gram381_run0 : Option (Grid 12) := box12112_4_gram381_run0Rows.map Grid.ofRows
private theorem box12112_4_gram381_run0_eq : (box12112_4_gram380_left.bind (run row12112Orientation.signs 8 0x76b376838632b3767683638286526532)) = box12112_4_gram381_run0 := by decide +kernel

private theorem box12112_4_gram381_run : box12112_4_gram380_left.bind (run row12112Orientation.signs 8 0x76b376838632b3767683638286526532) = box12112_4_gram381_run0 :=
  box12112_4_gram381_run0_eq

def box12112_4_gram381 : Tree 12 := .close 8 0x76b376838632b3767683638286526532
private theorem box12112_4_gram381_checked : box12112_4_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram380_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram381_run (by decide +kernel)

private def box12112_4_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram380_right.bind (run row12112Orientation.signs 6 0x513251205063865260322130))).map Grid.toRows)
private def box12112_4_gram382_run0 : Option (Grid 12) := box12112_4_gram382_run0Rows.map Grid.ofRows
private theorem box12112_4_gram382_run0_eq : (box12112_4_gram380_right.bind (run row12112Orientation.signs 6 0x513251205063865260322130)) = box12112_4_gram382_run0 := by decide +kernel

private theorem box12112_4_gram382_run : box12112_4_gram380_right.bind (run row12112Orientation.signs 6 0x513251205063865260322130) = box12112_4_gram382_run0 :=
  box12112_4_gram382_run0_eq

private def box12112_4_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram382_run0 0 0 3 6 (35262457621391) false).map Grid.toRows)
private def box12112_4_gram382_left : Option (Grid 12) := box12112_4_gram382_leftRows.map Grid.ofRows
private theorem box12112_4_gram382_left_eq : splitChild? row12112Orientation.signs box12112_4_gram382_run0 0 0 3 6 (35262457621391) false = box12112_4_gram382_left := by decide +kernel

private def box12112_4_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram382_run0 0 0 3 6 (35262457621391) true).map Grid.toRows)
private def box12112_4_gram382_right : Option (Grid 12) := box12112_4_gram382_rightRows.map Grid.ofRows
private theorem box12112_4_gram382_right_eq : splitChild? row12112Orientation.signs box12112_4_gram382_run0 0 0 3 6 (35262457621391) true = box12112_4_gram382_right := by decide +kernel

private theorem box12112_4_gram383_run : box12112_4_gram382_left.bind (run row12112Orientation.signs 0 0x0) = box12112_4_gram382_left :=
  run_from_zero row12112Orientation.signs 0 box12112_4_gram382_left

private def box12112_4_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram382_left 0 0 2 8 (-87316539266855) false).map Grid.toRows)
private def box12112_4_gram383_left : Option (Grid 12) := box12112_4_gram383_leftRows.map Grid.ofRows
private theorem box12112_4_gram383_left_eq : splitChild? row12112Orientation.signs box12112_4_gram382_left 0 0 2 8 (-87316539266855) false = box12112_4_gram383_left := by decide +kernel

private def box12112_4_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram382_left 0 0 2 8 (-87316539266855) true).map Grid.toRows)
private def box12112_4_gram383_right : Option (Grid 12) := box12112_4_gram383_rightRows.map Grid.ofRows
private theorem box12112_4_gram383_right_eq : splitChild? row12112Orientation.signs box12112_4_gram382_left 0 0 2 8 (-87316539266855) true = box12112_4_gram383_right := by decide +kernel

private def box12112_4_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram383_left.bind (run row12112Orientation.signs 1 0x8152))).map Grid.toRows)
private def box12112_4_gram384_run0 : Option (Grid 12) := box12112_4_gram384_run0Rows.map Grid.ofRows
private theorem box12112_4_gram384_run0_eq : (box12112_4_gram383_left.bind (run row12112Orientation.signs 1 0x8152)) = box12112_4_gram384_run0 := by decide +kernel

private theorem box12112_4_gram384_run : box12112_4_gram383_left.bind (run row12112Orientation.signs 1 0x8152) = box12112_4_gram384_run0 :=
  box12112_4_gram384_run0_eq

private def box12112_4_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram384_run0 0 0 2 3 (65750868399568) false).map Grid.toRows)
private def box12112_4_gram384_left : Option (Grid 12) := box12112_4_gram384_leftRows.map Grid.ofRows
private theorem box12112_4_gram384_left_eq : splitChild? row12112Orientation.signs box12112_4_gram384_run0 0 0 2 3 (65750868399568) false = box12112_4_gram384_left := by decide +kernel

private def box12112_4_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram384_run0 0 0 2 3 (65750868399568) true).map Grid.toRows)
private def box12112_4_gram384_right : Option (Grid 12) := box12112_4_gram384_rightRows.map Grid.ofRows
private theorem box12112_4_gram384_right_eq : splitChild? row12112Orientation.signs box12112_4_gram384_run0 0 0 2 3 (65750868399568) true = box12112_4_gram384_right := by decide +kernel

private def box12112_4_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram384_left.bind (run row12112Orientation.signs 7 0x8194918284618163863281326132))).map Grid.toRows)
private def box12112_4_gram385_run0 : Option (Grid 12) := box12112_4_gram385_run0Rows.map Grid.ofRows
private theorem box12112_4_gram385_run0_eq : (box12112_4_gram384_left.bind (run row12112Orientation.signs 7 0x8194918284618163863281326132)) = box12112_4_gram385_run0 := by decide +kernel

private theorem box12112_4_gram385_run : box12112_4_gram384_left.bind (run row12112Orientation.signs 7 0x8194918284618163863281326132) = box12112_4_gram385_run0 :=
  box12112_4_gram385_run0_eq

def box12112_4_gram385 : Tree 12 := .close 7 0x8194918284618163863281326132
private theorem box12112_4_gram385_checked : box12112_4_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram384_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram385_run (by decide +kernel)

private def box12112_4_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram384_right.bind (run row12112Orientation.signs 31 0x83b7b821b321b1a5b563b263b3726532b1325386b263b37286327283b263b372865265327281a1947283b263538291825182b16281326132513292712130))).map Grid.toRows)
private def box12112_4_gram386_run0 : Option (Grid 12) := box12112_4_gram386_run0Rows.map Grid.ofRows
private theorem box12112_4_gram386_run0_eq : (box12112_4_gram384_right.bind (run row12112Orientation.signs 31 0x83b7b821b321b1a5b563b263b3726532b1325386b263b37286327283b263b372865265327281a1947283b263538291825182b16281326132513292712130)) = box12112_4_gram386_run0 := by decide +kernel

private theorem box12112_4_gram386_run : box12112_4_gram384_right.bind (run row12112Orientation.signs 31 0x83b7b821b321b1a5b563b263b3726532b1325386b263b37286327283b263b372865265327281a1947283b263538291825182b16281326132513292712130) = box12112_4_gram386_run0 :=
  box12112_4_gram386_run0_eq

def box12112_4_gram386 : Tree 12 := .close 31 0x83b7b821b321b1a5b563b263b3726532b1325386b263b37286327283b263b372865265327281a1947283b263538291825182b16281326132513292712130
private theorem box12112_4_gram386_checked : box12112_4_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram384_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram386_run (by decide +kernel)

def box12112_4_gram384 : Tree 12 := .split 1 0x8152 2 3 (65750868399568) box12112_4_gram385 box12112_4_gram386
private theorem box12112_4_gram384_checked : box12112_4_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram383_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram384_run box12112_4_gram384_left_eq box12112_4_gram384_right_eq box12112_4_gram385_checked box12112_4_gram386_checked

private def box12112_4_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram383_right.bind (run row12112Orientation.signs 28 0x61949184816384536182916281326132438184616480213063b7538692863286768386326183816380636582638291826182608286528132))).map Grid.toRows)
private def box12112_4_gram387_run0 : Option (Grid 12) := box12112_4_gram387_run0Rows.map Grid.ofRows
private theorem box12112_4_gram387_run0_eq : (box12112_4_gram383_right.bind (run row12112Orientation.signs 28 0x61949184816384536182916281326132438184616480213063b7538692863286768386326183816380636582638291826182608286528132)) = box12112_4_gram387_run0 := by decide +kernel

private theorem box12112_4_gram387_run : box12112_4_gram383_right.bind (run row12112Orientation.signs 28 0x61949184816384536182916281326132438184616480213063b7538692863286768386326183816380636582638291826182608286528132) = box12112_4_gram387_run0 :=
  box12112_4_gram387_run0_eq

def box12112_4_gram387 : Tree 12 := .close 28 0x61949184816384536182916281326132438184616480213063b7538692863286768386326183816380636582638291826182608286528132
private theorem box12112_4_gram387_checked : box12112_4_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram387_run (by decide +kernel)

def box12112_4_gram383 : Tree 12 := .split 0 0x0 2 8 (-87316539266855) box12112_4_gram384 box12112_4_gram387
private theorem box12112_4_gram383_checked : box12112_4_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram382_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram383_run box12112_4_gram383_left_eq box12112_4_gram383_right_eq box12112_4_gram384_checked box12112_4_gram387_checked

private def box12112_4_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram382_right.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_4_gram388_run0 : Option (Grid 12) := box12112_4_gram388_run0Rows.map Grid.ofRows
private theorem box12112_4_gram388_run0_eq : (box12112_4_gram382_right.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_4_gram388_run0 := by decide +kernel

private theorem box12112_4_gram388_run : box12112_4_gram382_right.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_4_gram388_run0 :=
  box12112_4_gram388_run0_eq

private def box12112_4_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram388_run0 0 0 2 8 (-87316539266855) false).map Grid.toRows)
private def box12112_4_gram388_left : Option (Grid 12) := box12112_4_gram388_leftRows.map Grid.ofRows
private theorem box12112_4_gram388_left_eq : splitChild? row12112Orientation.signs box12112_4_gram388_run0 0 0 2 8 (-87316539266855) false = box12112_4_gram388_left := by decide +kernel

private def box12112_4_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram388_run0 0 0 2 8 (-87316539266855) true).map Grid.toRows)
private def box12112_4_gram388_right : Option (Grid 12) := box12112_4_gram388_rightRows.map Grid.ofRows
private theorem box12112_4_gram388_right_eq : splitChild? row12112Orientation.signs box12112_4_gram388_run0 0 0 2 8 (-87316539266855) true = box12112_4_gram388_right := by decide +kernel

private def box12112_4_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram388_left.bind (run row12112Orientation.signs 1 0x8152))).map Grid.toRows)
private def box12112_4_gram389_run0 : Option (Grid 12) := box12112_4_gram389_run0Rows.map Grid.ofRows
private theorem box12112_4_gram389_run0_eq : (box12112_4_gram388_left.bind (run row12112Orientation.signs 1 0x8152)) = box12112_4_gram389_run0 := by decide +kernel

private theorem box12112_4_gram389_run : box12112_4_gram388_left.bind (run row12112Orientation.signs 1 0x8152) = box12112_4_gram389_run0 :=
  box12112_4_gram389_run0_eq

private def box12112_4_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram389_run0 0 0 2 3 (65750868399568) false).map Grid.toRows)
private def box12112_4_gram389_left : Option (Grid 12) := box12112_4_gram389_leftRows.map Grid.ofRows
private theorem box12112_4_gram389_left_eq : splitChild? row12112Orientation.signs box12112_4_gram389_run0 0 0 2 3 (65750868399568) false = box12112_4_gram389_left := by decide +kernel

private def box12112_4_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram389_run0 0 0 2 3 (65750868399568) true).map Grid.toRows)
private def box12112_4_gram389_right : Option (Grid 12) := box12112_4_gram389_rightRows.map Grid.ofRows
private theorem box12112_4_gram389_right_eq : splitChild? row12112Orientation.signs box12112_4_gram389_run0 0 0 2 3 (65750868399568) true = box12112_4_gram389_right := by decide +kernel

private def box12112_4_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram389_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_4_gram390_run0 : Option (Grid 12) := box12112_4_gram390_run0Rows.map Grid.ofRows
private theorem box12112_4_gram390_run0_eq : (box12112_4_gram389_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_4_gram390_run0 := by decide +kernel

private theorem box12112_4_gram390_run : box12112_4_gram389_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_4_gram390_run0 :=
  box12112_4_gram390_run0_eq

def box12112_4_gram390 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_4_gram390_checked : box12112_4_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram389_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram390_run (by decide +kernel)

private def box12112_4_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram389_right.bind (run row12112Orientation.signs 23 0xb273b263b321b1a5a1947283b563b263b3729162728192717283b26391825182b162653281326132513292712130))).map Grid.toRows)
private def box12112_4_gram391_run0 : Option (Grid 12) := box12112_4_gram391_run0Rows.map Grid.ofRows
private theorem box12112_4_gram391_run0_eq : (box12112_4_gram389_right.bind (run row12112Orientation.signs 23 0xb273b263b321b1a5a1947283b563b263b3729162728192717283b26391825182b162653281326132513292712130)) = box12112_4_gram391_run0 := by decide +kernel

private theorem box12112_4_gram391_run : box12112_4_gram389_right.bind (run row12112Orientation.signs 23 0xb273b263b321b1a5a1947283b563b263b3729162728192717283b26391825182b162653281326132513292712130) = box12112_4_gram391_run0 :=
  box12112_4_gram391_run0_eq

def box12112_4_gram391 : Tree 12 := .close 23 0xb273b263b321b1a5a1947283b563b263b3729162728192717283b26391825182b162653281326132513292712130
private theorem box12112_4_gram391_checked : box12112_4_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram389_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram391_run (by decide +kernel)

def box12112_4_gram389 : Tree 12 := .split 1 0x8152 2 3 (65750868399568) box12112_4_gram390 box12112_4_gram391
private theorem box12112_4_gram389_checked : box12112_4_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram388_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram389_run box12112_4_gram389_left_eq box12112_4_gram389_right_eq box12112_4_gram390_checked box12112_4_gram391_checked

private def box12112_4_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram388_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_4_gram392_run0 : Option (Grid 12) := box12112_4_gram392_run0Rows.map Grid.ofRows
private theorem box12112_4_gram392_run0_eq : (box12112_4_gram388_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_4_gram392_run0 := by decide +kernel

private theorem box12112_4_gram392_run : box12112_4_gram388_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_4_gram392_run0 :=
  box12112_4_gram392_run0_eq

def box12112_4_gram392 : Tree 12 := .close 2 0x86328620
private theorem box12112_4_gram392_checked : box12112_4_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram392_run (by decide +kernel)

def box12112_4_gram388 : Tree 12 := .split 3 0x865265326032 2 8 (-87316539266855) box12112_4_gram389 box12112_4_gram392
private theorem box12112_4_gram388_checked : box12112_4_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram382_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram388_run box12112_4_gram388_left_eq box12112_4_gram388_right_eq box12112_4_gram389_checked box12112_4_gram392_checked

def box12112_4_gram382 : Tree 12 := .split 6 0x513251205063865260322130 3 6 (35262457621391) box12112_4_gram383 box12112_4_gram388
private theorem box12112_4_gram382_checked : box12112_4_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram380_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram382_run box12112_4_gram382_left_eq box12112_4_gram382_right_eq box12112_4_gram383_checked box12112_4_gram388_checked

def box12112_4_gram380 : Tree 12 := .split 0 0x0 2 3 (49085088907674) box12112_4_gram381 box12112_4_gram382
private theorem box12112_4_gram380_checked : box12112_4_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram379_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram380_run box12112_4_gram380_left_eq box12112_4_gram380_right_eq box12112_4_gram381_checked box12112_4_gram382_checked

private def box12112_4_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram379_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_4_gram393_run0 : Option (Grid 12) := box12112_4_gram393_run0Rows.map Grid.ofRows
private theorem box12112_4_gram393_run0_eq : (box12112_4_gram379_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_4_gram393_run0 := by decide +kernel

private theorem box12112_4_gram393_run : box12112_4_gram379_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_4_gram393_run0 :=
  box12112_4_gram393_run0_eq

def box12112_4_gram393 : Tree 12 := .close 2 0x86528632
private theorem box12112_4_gram393_checked : box12112_4_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram393_run (by decide +kernel)

def box12112_4_gram379 : Tree 12 := .split 3 0x613065326032 2 8 (-64400577118843) box12112_4_gram380 box12112_4_gram393
private theorem box12112_4_gram379_checked : box12112_4_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram378_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram379_run box12112_4_gram379_left_eq box12112_4_gram379_right_eq box12112_4_gram380_checked box12112_4_gram393_checked

private def box12112_4_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram378_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_4_gram394_run0 : Option (Grid 12) := box12112_4_gram394_run0Rows.map Grid.ofRows
private theorem box12112_4_gram394_run0_eq : (box12112_4_gram378_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_4_gram394_run0 := by decide +kernel

private theorem box12112_4_gram394_run : box12112_4_gram378_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_4_gram394_run0 :=
  box12112_4_gram394_run0_eq

private def box12112_4_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram394_run0 0 0 2 8 (-62993015669376) false).map Grid.toRows)
private def box12112_4_gram394_left : Option (Grid 12) := box12112_4_gram394_leftRows.map Grid.ofRows
private theorem box12112_4_gram394_left_eq : splitChild? row12112Orientation.signs box12112_4_gram394_run0 0 0 2 8 (-62993015669376) false = box12112_4_gram394_left := by decide +kernel

private def box12112_4_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram394_run0 0 0 2 8 (-62993015669376) true).map Grid.toRows)
private def box12112_4_gram394_right : Option (Grid 12) := box12112_4_gram394_rightRows.map Grid.ofRows
private theorem box12112_4_gram394_right_eq : splitChild? row12112Orientation.signs box12112_4_gram394_run0 0 0 2 8 (-62993015669376) true = box12112_4_gram394_right := by decide +kernel

private def box12112_4_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram394_left.bind (run row12112Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12112_4_gram395_run0 : Option (Grid 12) := box12112_4_gram395_run0Rows.map Grid.ofRows
private theorem box12112_4_gram395_run0_eq : (box12112_4_gram394_left.bind (run row12112Orientation.signs 2 0x72856582)) = box12112_4_gram395_run0 := by decide +kernel

private theorem box12112_4_gram395_run : box12112_4_gram394_left.bind (run row12112Orientation.signs 2 0x72856582) = box12112_4_gram395_run0 :=
  box12112_4_gram395_run0_eq

private def box12112_4_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram395_run0 0 0 2 3 (49085088907674) false).map Grid.toRows)
private def box12112_4_gram395_left : Option (Grid 12) := box12112_4_gram395_leftRows.map Grid.ofRows
private theorem box12112_4_gram395_left_eq : splitChild? row12112Orientation.signs box12112_4_gram395_run0 0 0 2 3 (49085088907674) false = box12112_4_gram395_left := by decide +kernel

private def box12112_4_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram395_run0 0 0 2 3 (49085088907674) true).map Grid.toRows)
private def box12112_4_gram395_right : Option (Grid 12) := box12112_4_gram395_rightRows.map Grid.ofRows
private theorem box12112_4_gram395_right_eq : splitChild? row12112Orientation.signs box12112_4_gram395_run0 0 0 2 3 (49085088907674) true = box12112_4_gram395_right := by decide +kernel

private def box12112_4_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram395_left.bind (run row12112Orientation.signs 14 0x83203276768576837283756382637263638280628652863265326032))).map Grid.toRows)
private def box12112_4_gram396_run0 : Option (Grid 12) := box12112_4_gram396_run0Rows.map Grid.ofRows
private theorem box12112_4_gram396_run0_eq : (box12112_4_gram395_left.bind (run row12112Orientation.signs 14 0x83203276768576837283756382637263638280628652863265326032)) = box12112_4_gram396_run0 := by decide +kernel

private theorem box12112_4_gram396_run : box12112_4_gram395_left.bind (run row12112Orientation.signs 14 0x83203276768576837283756382637263638280628652863265326032) = box12112_4_gram396_run0 :=
  box12112_4_gram396_run0_eq

def box12112_4_gram396 : Tree 12 := .close 14 0x83203276768576837283756382637263638280628652863265326032
private theorem box12112_4_gram396_checked : box12112_4_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram395_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram396_run (by decide +kernel)

private def box12112_4_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram395_right.bind (run row12112Orientation.signs 5 0x51626532613260322130))).map Grid.toRows)
private def box12112_4_gram397_run0 : Option (Grid 12) := box12112_4_gram397_run0Rows.map Grid.ofRows
private theorem box12112_4_gram397_run0_eq : (box12112_4_gram395_right.bind (run row12112Orientation.signs 5 0x51626532613260322130)) = box12112_4_gram397_run0 := by decide +kernel

private theorem box12112_4_gram397_run : box12112_4_gram395_right.bind (run row12112Orientation.signs 5 0x51626532613260322130) = box12112_4_gram397_run0 :=
  box12112_4_gram397_run0_eq

private def box12112_4_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram397_run0 0 0 3 6 (83676461988377) false).map Grid.toRows)
private def box12112_4_gram397_left : Option (Grid 12) := box12112_4_gram397_leftRows.map Grid.ofRows
private theorem box12112_4_gram397_left_eq : splitChild? row12112Orientation.signs box12112_4_gram397_run0 0 0 3 6 (83676461988377) false = box12112_4_gram397_left := by decide +kernel

private def box12112_4_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram397_run0 0 0 3 6 (83676461988377) true).map Grid.toRows)
private def box12112_4_gram397_right : Option (Grid 12) := box12112_4_gram397_rightRows.map Grid.ofRows
private theorem box12112_4_gram397_right_eq : splitChild? row12112Orientation.signs box12112_4_gram397_run0 0 0 3 6 (83676461988377) true = box12112_4_gram397_right := by decide +kernel

private def box12112_4_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram397_left.bind (run row12112Orientation.signs 4 0x7563726376838652))).map Grid.toRows)
private def box12112_4_gram398_run0 : Option (Grid 12) := box12112_4_gram398_run0Rows.map Grid.ofRows
private theorem box12112_4_gram398_run0_eq : (box12112_4_gram397_left.bind (run row12112Orientation.signs 4 0x7563726376838652)) = box12112_4_gram398_run0 := by decide +kernel

private theorem box12112_4_gram398_run : box12112_4_gram397_left.bind (run row12112Orientation.signs 4 0x7563726376838652) = box12112_4_gram398_run0 :=
  box12112_4_gram398_run0_eq

private def box12112_4_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram398_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram398_left : Option (Grid 12) := box12112_4_gram398_leftRows.map Grid.ofRows
private theorem box12112_4_gram398_left_eq : splitChild? row12112Orientation.signs box12112_4_gram398_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram398_left := by decide +kernel

private def box12112_4_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram398_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram398_right : Option (Grid 12) := box12112_4_gram398_rightRows.map Grid.ofRows
private theorem box12112_4_gram398_right_eq : splitChild? row12112Orientation.signs box12112_4_gram398_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram398_right := by decide +kernel

private def box12112_4_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram398_left.bind (run row12112Orientation.signs 12 0xb372b263b37286738173b263763271327283b1207285b063))).map Grid.toRows)
private def box12112_4_gram399_run0 : Option (Grid 12) := box12112_4_gram399_run0Rows.map Grid.ofRows
private theorem box12112_4_gram399_run0_eq : (box12112_4_gram398_left.bind (run row12112Orientation.signs 12 0xb372b263b37286738173b263763271327283b1207285b063)) = box12112_4_gram399_run0 := by decide +kernel

private theorem box12112_4_gram399_run : box12112_4_gram398_left.bind (run row12112Orientation.signs 12 0xb372b263b37286738173b263763271327283b1207285b063) = box12112_4_gram399_run0 :=
  box12112_4_gram399_run0_eq

private def box12112_4_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram399_run0 0 0 2 3 (65750868399568) false).map Grid.toRows)
private def box12112_4_gram399_left : Option (Grid 12) := box12112_4_gram399_leftRows.map Grid.ofRows
private theorem box12112_4_gram399_left_eq : splitChild? row12112Orientation.signs box12112_4_gram399_run0 0 0 2 3 (65750868399568) false = box12112_4_gram399_left := by decide +kernel

private def box12112_4_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram399_run0 0 0 2 3 (65750868399568) true).map Grid.toRows)
private def box12112_4_gram399_right : Option (Grid 12) := box12112_4_gram399_rightRows.map Grid.ofRows
private theorem box12112_4_gram399_right_eq : splitChild? row12112Orientation.signs box12112_4_gram399_run0 0 0 2 3 (65750868399568) true = box12112_4_gram399_right := by decide +kernel

private def box12112_4_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram399_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_4_gram400_run0 : Option (Grid 12) := box12112_4_gram400_run0Rows.map Grid.ofRows
private theorem box12112_4_gram400_run0_eq : (box12112_4_gram399_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_4_gram400_run0 := by decide +kernel

private theorem box12112_4_gram400_run : box12112_4_gram399_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_4_gram400_run0 :=
  box12112_4_gram400_run0_eq

def box12112_4_gram400 : Tree 12 := .close 1 0x8632
private theorem box12112_4_gram400_checked : box12112_4_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram399_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram400_run (by decide +kernel)

private def box12112_4_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram399_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563518291626532b13281326132513292712130))).map Grid.toRows)
private def box12112_4_gram401_run0 : Option (Grid 12) := box12112_4_gram401_run0Rows.map Grid.ofRows
private theorem box12112_4_gram401_run0_eq : (box12112_4_gram399_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563518291626532b13281326132513292712130)) = box12112_4_gram401_run0 := by decide +kernel

private theorem box12112_4_gram401_run : box12112_4_gram399_right.bind (run row12112Orientation.signs 12 0xb1a5a194b563518291626532b13281326132513292712130) = box12112_4_gram401_run0 :=
  box12112_4_gram401_run0_eq

def box12112_4_gram401 : Tree 12 := .close 12 0xb1a5a194b563518291626532b13281326132513292712130
private theorem box12112_4_gram401_checked : box12112_4_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram399_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram401_run (by decide +kernel)

def box12112_4_gram399 : Tree 12 := .split 12 0xb372b263b37286738173b263763271327283b1207285b063 2 3 (65750868399568) box12112_4_gram400 box12112_4_gram401
private theorem box12112_4_gram399_checked : box12112_4_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram398_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram399_run box12112_4_gram399_left_eq box12112_4_gram399_right_eq box12112_4_gram400_checked box12112_4_gram401_checked

private def box12112_4_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram398_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_4_gram402_run0 : Option (Grid 12) := box12112_4_gram402_run0Rows.map Grid.ofRows
private theorem box12112_4_gram402_run0_eq : (box12112_4_gram398_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_4_gram402_run0 := by decide +kernel

private theorem box12112_4_gram402_run : box12112_4_gram398_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_4_gram402_run0 :=
  box12112_4_gram402_run0_eq

def box12112_4_gram402 : Tree 12 := .close 2 0x86328620
private theorem box12112_4_gram402_checked : box12112_4_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram398_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram402_run (by decide +kernel)

def box12112_4_gram398 : Tree 12 := .split 4 0x7563726376838652 2 8 (-86612758542121) box12112_4_gram399 box12112_4_gram402
private theorem box12112_4_gram398_checked : box12112_4_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram397_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram398_run box12112_4_gram398_left_eq box12112_4_gram398_right_eq box12112_4_gram399_checked box12112_4_gram402_checked

private def box12112_4_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram397_right.bind (run row12112Orientation.signs 31 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b372b362b263b372b263b37272857563b26372637683865265326032))).map Grid.toRows)
private def box12112_4_gram403_run0 : Option (Grid 12) := box12112_4_gram403_run0Rows.map Grid.ofRows
private theorem box12112_4_gram403_run0_eq : (box12112_4_gram397_right.bind (run row12112Orientation.signs 31 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b372b362b263b372b263b37272857563b26372637683865265326032)) = box12112_4_gram403_run0 := by decide +kernel

private theorem box12112_4_gram403_run : box12112_4_gram397_right.bind (run row12112Orientation.signs 31 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b372b362b263b372b263b37272857563b26372637683865265326032) = box12112_4_gram403_run0 :=
  box12112_4_gram403_run0_eq

private def box12112_4_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram403_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram403_left : Option (Grid 12) := box12112_4_gram403_leftRows.map Grid.ofRows
private theorem box12112_4_gram403_left_eq : splitChild? row12112Orientation.signs box12112_4_gram403_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram403_left := by decide +kernel

private def box12112_4_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram403_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram403_right : Option (Grid 12) := box12112_4_gram403_rightRows.map Grid.ofRows
private theorem box12112_4_gram403_right_eq : splitChild? row12112Orientation.signs box12112_4_gram403_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram403_right := by decide +kernel

private def box12112_4_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram403_left.bind (run row12112Orientation.signs 14 0x10838173816280628632713261326032213032b77283b263b372b362))).map Grid.toRows)
private def box12112_4_gram404_run0 : Option (Grid 12) := box12112_4_gram404_run0Rows.map Grid.ofRows
private theorem box12112_4_gram404_run0_eq : (box12112_4_gram403_left.bind (run row12112Orientation.signs 14 0x10838173816280628632713261326032213032b77283b263b372b362)) = box12112_4_gram404_run0 := by decide +kernel

private theorem box12112_4_gram404_run : box12112_4_gram403_left.bind (run row12112Orientation.signs 14 0x10838173816280628632713261326032213032b77283b263b372b362) = box12112_4_gram404_run0 :=
  box12112_4_gram404_run0_eq

def box12112_4_gram404 : Tree 12 := .close 14 0x10838173816280628632713261326032213032b77283b263b372b362
private theorem box12112_4_gram404_checked : box12112_4_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram403_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram404_run (by decide +kernel)

private def box12112_4_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram403_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_4_gram405_run0 : Option (Grid 12) := box12112_4_gram405_run0Rows.map Grid.ofRows
private theorem box12112_4_gram405_run0_eq : (box12112_4_gram403_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_4_gram405_run0 := by decide +kernel

private theorem box12112_4_gram405_run : box12112_4_gram403_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_4_gram405_run0 :=
  box12112_4_gram405_run0_eq

def box12112_4_gram405 : Tree 12 := .close 2 0x86328620
private theorem box12112_4_gram405_checked : box12112_4_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram403_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram405_run (by decide +kernel)

def box12112_4_gram403 : Tree 12 := .split 31 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b263b372b263b372b362b263b372b263b37272857563b26372637683865265326032 2 8 (-86612758542121) box12112_4_gram404 box12112_4_gram405
private theorem box12112_4_gram403_checked : box12112_4_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram397_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram403_run box12112_4_gram403_left_eq box12112_4_gram403_right_eq box12112_4_gram404_checked box12112_4_gram405_checked

def box12112_4_gram397 : Tree 12 := .split 5 0x51626532613260322130 3 6 (83676461988377) box12112_4_gram398 box12112_4_gram403
private theorem box12112_4_gram397_checked : box12112_4_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram395_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram397_run box12112_4_gram397_left_eq box12112_4_gram397_right_eq box12112_4_gram398_checked box12112_4_gram403_checked

def box12112_4_gram395 : Tree 12 := .split 2 0x72856582 2 3 (49085088907674) box12112_4_gram396 box12112_4_gram397
private theorem box12112_4_gram395_checked : box12112_4_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram395_run box12112_4_gram395_left_eq box12112_4_gram395_right_eq box12112_4_gram396_checked box12112_4_gram397_checked

private def box12112_4_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram394_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_4_gram406_run0 : Option (Grid 12) := box12112_4_gram406_run0Rows.map Grid.ofRows
private theorem box12112_4_gram406_run0_eq : (box12112_4_gram394_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_4_gram406_run0 := by decide +kernel

private theorem box12112_4_gram406_run : box12112_4_gram394_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_4_gram406_run0 :=
  box12112_4_gram406_run0_eq

private def box12112_4_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram406_run0 0 0 2 3 (49085088907674) false).map Grid.toRows)
private def box12112_4_gram406_left : Option (Grid 12) := box12112_4_gram406_leftRows.map Grid.ofRows
private theorem box12112_4_gram406_left_eq : splitChild? row12112Orientation.signs box12112_4_gram406_run0 0 0 2 3 (49085088907674) false = box12112_4_gram406_left := by decide +kernel

private def box12112_4_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram406_run0 0 0 2 3 (49085088907674) true).map Grid.toRows)
private def box12112_4_gram406_right : Option (Grid 12) := box12112_4_gram406_rightRows.map Grid.ofRows
private theorem box12112_4_gram406_right_eq : splitChild? row12112Orientation.signs box12112_4_gram406_run0 0 0 2 3 (49085088907674) true = box12112_4_gram406_right := by decide +kernel

private def box12112_4_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram406_left.bind (run row12112Orientation.signs 2 0x63526532))).map Grid.toRows)
private def box12112_4_gram407_run0 : Option (Grid 12) := box12112_4_gram407_run0Rows.map Grid.ofRows
private theorem box12112_4_gram407_run0_eq : (box12112_4_gram406_left.bind (run row12112Orientation.signs 2 0x63526532)) = box12112_4_gram407_run0 := by decide +kernel

private theorem box12112_4_gram407_run : box12112_4_gram406_left.bind (run row12112Orientation.signs 2 0x63526532) = box12112_4_gram407_run0 :=
  box12112_4_gram407_run0_eq

def box12112_4_gram407 : Tree 12 := .close 2 0x63526532
private theorem box12112_4_gram407_checked : box12112_4_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram406_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram407_run (by decide +kernel)

private def box12112_4_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram406_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130))).map Grid.toRows)
private def box12112_4_gram408_run0 : Option (Grid 12) := box12112_4_gram408_run0Rows.map Grid.ofRows
private theorem box12112_4_gram408_run0_eq : (box12112_4_gram406_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130)) = box12112_4_gram408_run0 := by decide +kernel

private theorem box12112_4_gram408_run : box12112_4_gram406_right.bind (run row12112Orientation.signs 6 0x816361828632813261322130) = box12112_4_gram408_run0 :=
  box12112_4_gram408_run0_eq

def box12112_4_gram408 : Tree 12 := .close 6 0x816361828632813261322130
private theorem box12112_4_gram408_checked : box12112_4_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram406_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram408_run (by decide +kernel)

def box12112_4_gram406 : Tree 12 := .split 1 0x6582 2 3 (49085088907674) box12112_4_gram407 box12112_4_gram408
private theorem box12112_4_gram406_checked : box12112_4_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram394_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram406_run box12112_4_gram406_left_eq box12112_4_gram406_right_eq box12112_4_gram407_checked box12112_4_gram408_checked

def box12112_4_gram394 : Tree 12 := .split 2 0x61308673 2 8 (-62993015669376) box12112_4_gram395 box12112_4_gram406
private theorem box12112_4_gram394_checked : box12112_4_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram378_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram394_run box12112_4_gram394_left_eq box12112_4_gram394_right_eq box12112_4_gram395_checked box12112_4_gram406_checked

def box12112_4_gram378 : Tree 12 := .split 0 0x0 3 6 (59469459804884) box12112_4_gram379 box12112_4_gram394
private theorem box12112_4_gram378_checked : box12112_4_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram377_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram378_run box12112_4_gram378_left_eq box12112_4_gram378_right_eq box12112_4_gram379_checked box12112_4_gram394_checked

private def box12112_4_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram377_right.bind (run row12112Orientation.signs 15 0x321086526532213032102130321021303210213032102130321042537230))).map Grid.toRows)
private def box12112_4_gram409_run0 : Option (Grid 12) := box12112_4_gram409_run0Rows.map Grid.ofRows
private theorem box12112_4_gram409_run0_eq : (box12112_4_gram377_right.bind (run row12112Orientation.signs 15 0x321086526532213032102130321021303210213032102130321042537230)) = box12112_4_gram409_run0 := by decide +kernel

private theorem box12112_4_gram409_run : box12112_4_gram377_right.bind (run row12112Orientation.signs 15 0x321086526532213032102130321021303210213032102130321042537230) = box12112_4_gram409_run0 :=
  box12112_4_gram409_run0_eq

private def box12112_4_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram409_run0 0 0 3 6 (59469459804884) false).map Grid.toRows)
private def box12112_4_gram409_left : Option (Grid 12) := box12112_4_gram409_leftRows.map Grid.ofRows
private theorem box12112_4_gram409_left_eq : splitChild? row12112Orientation.signs box12112_4_gram409_run0 0 0 3 6 (59469459804884) false = box12112_4_gram409_left := by decide +kernel

private def box12112_4_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram409_run0 0 0 3 6 (59469459804884) true).map Grid.toRows)
private def box12112_4_gram409_right : Option (Grid 12) := box12112_4_gram409_rightRows.map Grid.ofRows
private theorem box12112_4_gram409_right_eq : splitChild? row12112Orientation.signs box12112_4_gram409_run0 0 0 3 6 (59469459804884) true = box12112_4_gram409_right := by decide +kernel

private def box12112_4_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram409_left.bind (run row12112Orientation.signs 4 0x5132512050626032))).map Grid.toRows)
private def box12112_4_gram410_run0 : Option (Grid 12) := box12112_4_gram410_run0Rows.map Grid.ofRows
private theorem box12112_4_gram410_run0_eq : (box12112_4_gram409_left.bind (run row12112Orientation.signs 4 0x5132512050626032)) = box12112_4_gram410_run0 := by decide +kernel

private theorem box12112_4_gram410_run : box12112_4_gram409_left.bind (run row12112Orientation.signs 4 0x5132512050626032) = box12112_4_gram410_run0 :=
  box12112_4_gram410_run0_eq

private def box12112_4_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram410_run0 0 0 2 8 (-62993015669376) false).map Grid.toRows)
private def box12112_4_gram410_left : Option (Grid 12) := box12112_4_gram410_leftRows.map Grid.ofRows
private theorem box12112_4_gram410_left_eq : splitChild? row12112Orientation.signs box12112_4_gram410_run0 0 0 2 8 (-62993015669376) false = box12112_4_gram410_left := by decide +kernel

private def box12112_4_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram410_run0 0 0 2 8 (-62993015669376) true).map Grid.toRows)
private def box12112_4_gram410_right : Option (Grid 12) := box12112_4_gram410_rightRows.map Grid.ofRows
private theorem box12112_4_gram410_right_eq : splitChild? row12112Orientation.signs box12112_4_gram410_run0 0 0 2 8 (-62993015669376) true = box12112_4_gram410_right := by decide +kernel

private def box12112_4_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram410_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_4_gram411_run0 : Option (Grid 12) := box12112_4_gram411_run0Rows.map Grid.ofRows
private theorem box12112_4_gram411_run0_eq : (box12112_4_gram410_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_4_gram411_run0 := by decide +kernel

private theorem box12112_4_gram411_run : box12112_4_gram410_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_4_gram411_run0 :=
  box12112_4_gram411_run0_eq

private def box12112_4_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram411_run0 0 0 3 6 (35262457621391) false).map Grid.toRows)
private def box12112_4_gram411_left : Option (Grid 12) := box12112_4_gram411_leftRows.map Grid.ofRows
private theorem box12112_4_gram411_left_eq : splitChild? row12112Orientation.signs box12112_4_gram411_run0 0 0 3 6 (35262457621391) false = box12112_4_gram411_left := by decide +kernel

private def box12112_4_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram411_run0 0 0 3 6 (35262457621391) true).map Grid.toRows)
private def box12112_4_gram411_right : Option (Grid 12) := box12112_4_gram411_rightRows.map Grid.ofRows
private theorem box12112_4_gram411_right_eq : splitChild? row12112Orientation.signs box12112_4_gram411_run0 0 0 3 6 (35262457621391) true = box12112_4_gram411_right := by decide +kernel

private def box12112_4_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram411_left.bind (run row12112Orientation.signs 7 0x902170637683b162613260326130))).map Grid.toRows)
private def box12112_4_gram412_run0 : Option (Grid 12) := box12112_4_gram412_run0Rows.map Grid.ofRows
private theorem box12112_4_gram412_run0_eq : (box12112_4_gram411_left.bind (run row12112Orientation.signs 7 0x902170637683b162613260326130)) = box12112_4_gram412_run0 := by decide +kernel

private theorem box12112_4_gram412_run : box12112_4_gram411_left.bind (run row12112Orientation.signs 7 0x902170637683b162613260326130) = box12112_4_gram412_run0 :=
  box12112_4_gram412_run0_eq

private def box12112_4_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram412_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram412_left : Option (Grid 12) := box12112_4_gram412_leftRows.map Grid.ofRows
private theorem box12112_4_gram412_left_eq : splitChild? row12112Orientation.signs box12112_4_gram412_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram412_left := by decide +kernel

private def box12112_4_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram412_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram412_right : Option (Grid 12) := box12112_4_gram412_rightRows.map Grid.ofRows
private theorem box12112_4_gram412_right_eq : splitChild? row12112Orientation.signs box12112_4_gram412_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram412_right := by decide +kernel

private def box12112_4_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram412_left.bind (run row12112Orientation.signs 6 0x927190719183936272838132))).map Grid.toRows)
private def box12112_4_gram413_run0 : Option (Grid 12) := box12112_4_gram413_run0Rows.map Grid.ofRows
private theorem box12112_4_gram413_run0_eq : (box12112_4_gram412_left.bind (run row12112Orientation.signs 6 0x927190719183936272838132)) = box12112_4_gram413_run0 := by decide +kernel

private theorem box12112_4_gram413_run : box12112_4_gram412_left.bind (run row12112Orientation.signs 6 0x927190719183936272838132) = box12112_4_gram413_run0 :=
  box12112_4_gram413_run0_eq

private def box12112_4_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram413_run0 0 0 3 6 (23158956529644) false).map Grid.toRows)
private def box12112_4_gram413_left : Option (Grid 12) := box12112_4_gram413_leftRows.map Grid.ofRows
private theorem box12112_4_gram413_left_eq : splitChild? row12112Orientation.signs box12112_4_gram413_run0 0 0 3 6 (23158956529644) false = box12112_4_gram413_left := by decide +kernel

private def box12112_4_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram413_run0 0 0 3 6 (23158956529644) true).map Grid.toRows)
private def box12112_4_gram413_right : Option (Grid 12) := box12112_4_gram413_rightRows.map Grid.ofRows
private theorem box12112_4_gram413_right_eq : splitChild? row12112Orientation.signs box12112_4_gram413_run0 0 0 3 6 (23158956529644) true = box12112_4_gram413_right := by decide +kernel

private def box12112_4_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram413_left.bind (run row12112Orientation.signs 32 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b26372638063b37271329071869076837183b26372638063907186908130b376768391838063869080639071869080637063907186907683906370639362653261326032))).map Grid.toRows)
private def box12112_4_gram414_run0 : Option (Grid 12) := box12112_4_gram414_run0Rows.map Grid.ofRows
private theorem box12112_4_gram414_run0_eq : (box12112_4_gram413_left.bind (run row12112Orientation.signs 32 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b26372638063b37271329071869076837183b26372638063907186908130b376768391838063869080639071869080637063907186907683906370639362653261326032)) = box12112_4_gram414_run0 := by decide +kernel

private def box12112_4_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram414_run0.bind (run row12112Orientation.signs 32 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b2637263))).map Grid.toRows)
private def box12112_4_gram414_run32 : Option (Grid 12) := box12112_4_gram414_run32Rows.map Grid.ofRows
private theorem box12112_4_gram414_run32_eq : (box12112_4_gram414_run0.bind (run row12112Orientation.signs 32 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b2637263)) = box12112_4_gram414_run32 := by decide +kernel

private def box12112_4_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram414_run32.bind (run row12112Orientation.signs 32 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063))).map Grid.toRows)
private def box12112_4_gram414_run64 : Option (Grid 12) := box12112_4_gram414_run64Rows.map Grid.ofRows
private theorem box12112_4_gram414_run64_eq : (box12112_4_gram414_run32.bind (run row12112Orientation.signs 32 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063)) = box12112_4_gram414_run64 := by decide +kernel

private def box12112_4_gram414_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram414_run64.bind (run row12112Orientation.signs 14 0xb38753866194b873b863b2637263816380636582907186906480b387))).map Grid.toRows)
private def box12112_4_gram414_run96 : Option (Grid 12) := box12112_4_gram414_run96Rows.map Grid.ofRows
private theorem box12112_4_gram414_run96_eq : (box12112_4_gram414_run64.bind (run row12112Orientation.signs 14 0xb38753866194b873b863b2637263816380636582907186906480b387)) = box12112_4_gram414_run96 := by decide +kernel

private theorem box12112_4_gram414_run : box12112_4_gram413_left.bind (run row12112Orientation.signs 110 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b26372638063b37271329071869076837183b26372638063907186908130b376768391838063869080639071869080637063907186907683906370639362653261326032) = box12112_4_gram414_run96 :=
  run_from_eq row12112Orientation.signs 32 78 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b26372638063b37271329071869076837183b26372638063907186908130b376768391838063869080639071869080637063907186907683906370639362653261326032 box12112_4_gram414_run0_eq (run_from_eq row12112Orientation.signs 32 46 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b2637263 box12112_4_gram414_run32_eq (run_from_eq row12112Orientation.signs 32 14 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063 box12112_4_gram414_run64_eq (box12112_4_gram414_run96_eq)))

private def box12112_4_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram414_run96 0 0 2 8 (-98422629978494) false).map Grid.toRows)
private def box12112_4_gram414_left : Option (Grid 12) := box12112_4_gram414_leftRows.map Grid.ofRows
private theorem box12112_4_gram414_left_eq : splitChild? row12112Orientation.signs box12112_4_gram414_run96 0 0 2 8 (-98422629978494) false = box12112_4_gram414_left := by decide +kernel

private def box12112_4_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram414_run96 0 0 2 8 (-98422629978494) true).map Grid.toRows)
private def box12112_4_gram414_right : Option (Grid 12) := box12112_4_gram414_rightRows.map Grid.ofRows
private theorem box12112_4_gram414_right_eq : splitChild? row12112Orientation.signs box12112_4_gram414_run96 0 0 2 8 (-98422629978494) true = box12112_4_gram414_right := by decide +kernel

private def box12112_4_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram414_left.bind (run row12112Orientation.signs 18 0x71b6b1a5a194619476b3768391837183b563816365825182b17286328132713286906480))).map Grid.toRows)
private def box12112_4_gram415_run0 : Option (Grid 12) := box12112_4_gram415_run0Rows.map Grid.ofRows
private theorem box12112_4_gram415_run0_eq : (box12112_4_gram414_left.bind (run row12112Orientation.signs 18 0x71b6b1a5a194619476b3768391837183b563816365825182b17286328132713286906480)) = box12112_4_gram415_run0 := by decide +kernel

private theorem box12112_4_gram415_run : box12112_4_gram414_left.bind (run row12112Orientation.signs 18 0x71b6b1a5a194619476b3768391837183b563816365825182b17286328132713286906480) = box12112_4_gram415_run0 :=
  box12112_4_gram415_run0_eq

def box12112_4_gram415 : Tree 12 := .close 18 0x71b6b1a5a194619476b3768391837183b563816365825182b17286328132713286906480
private theorem box12112_4_gram415_checked : box12112_4_gram415.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram414_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram415_run (by decide +kernel)

private def box12112_4_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram414_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56365825182b1728132))).map Grid.toRows)
private def box12112_4_gram416_run0 : Option (Grid 12) := box12112_4_gram416_run0Rows.map Grid.ofRows
private theorem box12112_4_gram416_run0_eq : (box12112_4_gram414_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56365825182b1728132)) = box12112_4_gram416_run0 := by decide +kernel

private theorem box12112_4_gram416_run : box12112_4_gram414_right.bind (run row12112Orientation.signs 7 0xb1a5a194b56365825182b1728132) = box12112_4_gram416_run0 :=
  box12112_4_gram416_run0_eq

def box12112_4_gram416 : Tree 12 := .close 7 0xb1a5a194b56365825182b1728132
private theorem box12112_4_gram416_checked : box12112_4_gram416.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram414_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram416_run (by decide +kernel)

def box12112_4_gram414 : Tree 12 := .split 110 0xb38753866194b873b863b2637263816380636582907186906480b38761947683b873b863906380637063936271329271907186906480b38776b3b873b863726380637063713290718690b38776b37683b873b8637263906380637063b3729362713292719071869076b37683b2637263906380637063b37271329071869076b376839183b2637263b3729362713270329271907186907683b26372638063b37271329071869076837183b26372638063907186908130b376768391838063869080639071869080637063907186907683906370639362653261326032 2 8 (-98422629978494) box12112_4_gram415 box12112_4_gram416
private theorem box12112_4_gram414_checked : box12112_4_gram414.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram413_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram414_run box12112_4_gram414_left_eq box12112_4_gram414_right_eq box12112_4_gram415_checked box12112_4_gram416_checked

private def box12112_4_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram413_right.bind (run row12112Orientation.signs 32 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132907186907683b26372638063b37271329071869076837183b2637263806386908130b37676838063869080639071869070639071768391837063936290626032))).map Grid.toRows)
private def box12112_4_gram417_run0 : Option (Grid 12) := box12112_4_gram417_run0Rows.map Grid.ofRows
private theorem box12112_4_gram417_run0_eq : (box12112_4_gram413_right.bind (run row12112Orientation.signs 32 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132907186907683b26372638063b37271329071869076837183b2637263806386908130b37676838063869080639071869070639071768391837063936290626032)) = box12112_4_gram417_run0 := by decide +kernel

private def box12112_4_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram417_run0.bind (run row12112Orientation.signs 31 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132))).map Grid.toRows)
private def box12112_4_gram417_run32 : Option (Grid 12) := box12112_4_gram417_run32Rows.map Grid.ofRows
private theorem box12112_4_gram417_run32_eq : (box12112_4_gram417_run0.bind (run row12112Orientation.signs 31 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132)) = box12112_4_gram417_run32 := by decide +kernel

private theorem box12112_4_gram417_run : box12112_4_gram413_right.bind (run row12112Orientation.signs 63 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132907186907683b26372638063b37271329071869076837183b2637263806386908130b37676838063869080639071869070639071768391837063936290626032) = box12112_4_gram417_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132907186907683b26372638063b37271329071869076837183b2637263806386908130b37676838063869080639071869070639071768391837063936290626032 box12112_4_gram417_run0_eq (box12112_4_gram417_run32_eq)

private def box12112_4_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram417_run32 0 0 2 8 (-98422629978494) false).map Grid.toRows)
private def box12112_4_gram417_left : Option (Grid 12) := box12112_4_gram417_leftRows.map Grid.ofRows
private theorem box12112_4_gram417_left_eq : splitChild? row12112Orientation.signs box12112_4_gram417_run32 0 0 2 8 (-98422629978494) false = box12112_4_gram417_left := by decide +kernel

private def box12112_4_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram417_run32 0 0 2 8 (-98422629978494) true).map Grid.toRows)
private def box12112_4_gram417_right : Option (Grid 12) := box12112_4_gram417_rightRows.map Grid.ofRows
private theorem box12112_4_gram417_right_eq : splitChild? row12112Orientation.signs box12112_4_gram417_run32 0 0 2 8 (-98422629978494) true = box12112_4_gram417_right := by decide +kernel

private def box12112_4_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram417_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b263658251828632653281328130))).map Grid.toRows)
private def box12112_4_gram418_run0 : Option (Grid 12) := box12112_4_gram418_run0Rows.map Grid.ofRows
private theorem box12112_4_gram418_run0_eq : (box12112_4_gram417_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b263658251828632653281328130)) = box12112_4_gram418_run0 := by decide +kernel

private theorem box12112_4_gram418_run : box12112_4_gram417_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194728391837183b563b263658251828632653281328130) = box12112_4_gram418_run0 :=
  box12112_4_gram418_run0_eq

def box12112_4_gram418 : Tree 12 := .close 14 0x21b7b1a5a194728391837183b563b263658251828632653281328130
private theorem box12112_4_gram418_checked : box12112_4_gram418.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram417_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram418_run (by decide +kernel)

private def box12112_4_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram417_right.bind (run row12112Orientation.signs 8 0xb1a5a194b563658291825182b1728132))).map Grid.toRows)
private def box12112_4_gram419_run0 : Option (Grid 12) := box12112_4_gram419_run0Rows.map Grid.ofRows
private theorem box12112_4_gram419_run0_eq : (box12112_4_gram417_right.bind (run row12112Orientation.signs 8 0xb1a5a194b563658291825182b1728132)) = box12112_4_gram419_run0 := by decide +kernel

private theorem box12112_4_gram419_run : box12112_4_gram417_right.bind (run row12112Orientation.signs 8 0xb1a5a194b563658291825182b1728132) = box12112_4_gram419_run0 :=
  box12112_4_gram419_run0_eq

def box12112_4_gram419 : Tree 12 := .close 8 0xb1a5a194b563658291825182b1728132
private theorem box12112_4_gram419_checked : box12112_4_gram419.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram417_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram419_run (by decide +kernel)

def box12112_4_gram417 : Tree 12 := .split 63 0xb38780638690b8638063907186908063706371329071869076b37263806370638690b38776b37683b873b863b372713290718690b26372638063b3727132907186907683b26372638063b37271329071869076837183b2637263806386908130b37676838063869080639071869070639071768391837063936290626032 2 8 (-98422629978494) box12112_4_gram418 box12112_4_gram419
private theorem box12112_4_gram417_checked : box12112_4_gram417.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram413_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram417_run box12112_4_gram417_left_eq box12112_4_gram417_right_eq box12112_4_gram418_checked box12112_4_gram419_checked

def box12112_4_gram413 : Tree 12 := .split 6 0x927190719183936272838132 3 6 (23158956529644) box12112_4_gram414 box12112_4_gram417
private theorem box12112_4_gram413_checked : box12112_4_gram413.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram412_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram413_run box12112_4_gram413_left_eq box12112_4_gram413_right_eq box12112_4_gram414_checked box12112_4_gram417_checked

private def box12112_4_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram412_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264808063863286528132))).map Grid.toRows)
private def box12112_4_gram420_run0 : Option (Grid 12) := box12112_4_gram420_run0Rows.map Grid.ofRows
private theorem box12112_4_gram420_run0_eq : (box12112_4_gram412_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264808063863286528132)) = box12112_4_gram420_run0 := by decide +kernel

private theorem box12112_4_gram420_run : box12112_4_gram412_right.bind (run row12112Orientation.signs 10 0x6194918484616194918264808063863286528132) = box12112_4_gram420_run0 :=
  box12112_4_gram420_run0_eq

def box12112_4_gram420 : Tree 12 := .close 10 0x6194918484616194918264808063863286528132
private theorem box12112_4_gram420_checked : box12112_4_gram420.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram412_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram420_run (by decide +kernel)

def box12112_4_gram412 : Tree 12 := .split 7 0x902170637683b162613260326130 2 8 (-86612758542121) box12112_4_gram413 box12112_4_gram420
private theorem box12112_4_gram412_checked : box12112_4_gram412.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram411_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram412_run box12112_4_gram412_left_eq box12112_4_gram412_right_eq box12112_4_gram413_checked box12112_4_gram420_checked

private def box12112_4_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram411_right.bind (run row12112Orientation.signs 12 0x8690907170639162768391639362b1629062613260326130))).map Grid.toRows)
private def box12112_4_gram421_run0 : Option (Grid 12) := box12112_4_gram421_run0Rows.map Grid.ofRows
private theorem box12112_4_gram421_run0_eq : (box12112_4_gram411_right.bind (run row12112Orientation.signs 12 0x8690907170639162768391639362b1629062613260326130)) = box12112_4_gram421_run0 := by decide +kernel

private theorem box12112_4_gram421_run : box12112_4_gram411_right.bind (run row12112Orientation.signs 12 0x8690907170639162768391639362b1629062613260326130) = box12112_4_gram421_run0 :=
  box12112_4_gram421_run0_eq

private def box12112_4_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram421_run0 0 0 2 8 (-86612758542121) false).map Grid.toRows)
private def box12112_4_gram421_left : Option (Grid 12) := box12112_4_gram421_leftRows.map Grid.ofRows
private theorem box12112_4_gram421_left_eq : splitChild? row12112Orientation.signs box12112_4_gram421_run0 0 0 2 8 (-86612758542121) false = box12112_4_gram421_left := by decide +kernel

private def box12112_4_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram421_run0 0 0 2 8 (-86612758542121) true).map Grid.toRows)
private def box12112_4_gram421_right : Option (Grid 12) := box12112_4_gram421_rightRows.map Grid.ofRows
private theorem box12112_4_gram421_right_eq : splitChild? row12112Orientation.signs box12112_4_gram421_run0 0 0 2 8 (-86612758542121) true = box12112_4_gram421_right := by decide +kernel

private def box12112_4_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram421_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_4_gram422_run0 : Option (Grid 12) := box12112_4_gram422_run0Rows.map Grid.ofRows
private theorem box12112_4_gram422_run0_eq : (box12112_4_gram421_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_4_gram422_run0 := by decide +kernel

private theorem box12112_4_gram422_run : box12112_4_gram421_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_4_gram422_run0 :=
  box12112_4_gram422_run0_eq

private def box12112_4_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram422_run0 0 0 3 6 (47365958713137) false).map Grid.toRows)
private def box12112_4_gram422_left : Option (Grid 12) := box12112_4_gram422_leftRows.map Grid.ofRows
private theorem box12112_4_gram422_left_eq : splitChild? row12112Orientation.signs box12112_4_gram422_run0 0 0 3 6 (47365958713137) false = box12112_4_gram422_left := by decide +kernel

private def box12112_4_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram422_run0 0 0 3 6 (47365958713137) true).map Grid.toRows)
private def box12112_4_gram422_right : Option (Grid 12) := box12112_4_gram422_rightRows.map Grid.ofRows
private theorem box12112_4_gram422_right_eq : splitChild? row12112Orientation.signs box12112_4_gram422_run0 0 0 3 6 (47365958713137) true = box12112_4_gram422_right := by decide +kernel

private def box12112_4_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram422_left.bind (run row12112Orientation.signs 32 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b263726380634391403186906480b376768380639362439192714031869072638063936243919271907186907683726380637063936292719071869076838063706391629062653261326032))).map Grid.toRows)
private def box12112_4_gram423_run0 : Option (Grid 12) := box12112_4_gram423_run0Rows.map Grid.ofRows
private theorem box12112_4_gram423_run0_eq : (box12112_4_gram422_left.bind (run row12112Orientation.signs 32 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b263726380634391403186906480b376768380639362439192714031869072638063936243919271907186907683726380637063936292719071869076838063706391629062653261326032)) = box12112_4_gram423_run0 := by decide +kernel

private def box12112_4_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram423_run0.bind (run row12112Orientation.signs 32 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b26372638063439140318690))).map Grid.toRows)
private def box12112_4_gram423_run32 : Option (Grid 12) := box12112_4_gram423_run32Rows.map Grid.ofRows
private theorem box12112_4_gram423_run32_eq : (box12112_4_gram423_run0.bind (run row12112Orientation.signs 32 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b26372638063439140318690)) = box12112_4_gram423_run32 := by decide +kernel

private def box12112_4_gram423_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram423_run32.bind (run row12112Orientation.signs 32 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b372936291624391))).map Grid.toRows)
private def box12112_4_gram423_run64 : Option (Grid 12) := box12112_4_gram423_run64Rows.map Grid.ofRows
private theorem box12112_4_gram423_run64_eq : (box12112_4_gram423_run32.bind (run row12112Orientation.signs 32 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b372936291624391)) = box12112_4_gram423_run64 := by decide +kernel

private def box12112_4_gram423_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram423_run64.bind (run row12112Orientation.signs 12 0x619464838453546143218690421042a56194a2b190715461))).map Grid.toRows)
private def box12112_4_gram423_run96 : Option (Grid 12) := box12112_4_gram423_run96Rows.map Grid.ofRows
private theorem box12112_4_gram423_run96_eq : (box12112_4_gram423_run64.bind (run row12112Orientation.signs 12 0x619464838453546143218690421042a56194a2b190715461)) = box12112_4_gram423_run96 := by decide +kernel

private theorem box12112_4_gram423_run : box12112_4_gram422_left.bind (run row12112Orientation.signs 108 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b263726380634391403186906480b376768380639362439192714031869072638063936243919271907186907683726380637063936292719071869076838063706391629062653261326032) = box12112_4_gram423_run96 :=
  run_from_eq row12112Orientation.signs 32 76 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b263726380634391403186906480b376768380639362439192714031869072638063936243919271907186907683726380637063936292719071869076838063706391629062653261326032 box12112_4_gram423_run0_eq (run_from_eq row12112Orientation.signs 32 44 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b26372638063439140318690 box12112_4_gram423_run32_eq (run_from_eq row12112Orientation.signs 32 12 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b372936291624391 box12112_4_gram423_run64_eq (box12112_4_gram423_run96_eq)))

def box12112_4_gram423 : Tree 12 := .close 108 0x619464838453546143218690421042a56194a2b19071546140316480b1a5a1946194b563b2638063b372b172916243914031869064806194b2638063b3729162439190714031869064806194b2638063b37293629162439192714031869064806194b2638063b37293629162439192719071869064806194b2638063b3729162713240318690648061947283b263726380634391403186906480b376768380639362439192714031869072638063936243919271907186907683726380637063936292719071869076838063706391629062653261326032
private theorem box12112_4_gram423_checked : box12112_4_gram423.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram422_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram423_run (by decide +kernel)

private def box12112_4_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram422_right.bind (run row12112Orientation.signs 16 0x6194643243214210429664804031869043919071706393629162906261326032))).map Grid.toRows)
private def box12112_4_gram424_run0 : Option (Grid 12) := box12112_4_gram424_run0Rows.map Grid.ofRows
private theorem box12112_4_gram424_run0_eq : (box12112_4_gram422_right.bind (run row12112Orientation.signs 16 0x6194643243214210429664804031869043919071706393629162906261326032)) = box12112_4_gram424_run0 := by decide +kernel

private theorem box12112_4_gram424_run : box12112_4_gram422_right.bind (run row12112Orientation.signs 16 0x6194643243214210429664804031869043919071706393629162906261326032) = box12112_4_gram424_run0 :=
  box12112_4_gram424_run0_eq

def box12112_4_gram424 : Tree 12 := .close 16 0x6194643243214210429664804031869043919071706393629162906261326032
private theorem box12112_4_gram424_checked : box12112_4_gram424.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram422_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram424_run (by decide +kernel)

def box12112_4_gram422 : Tree 12 := .split 2 0x92717283 3 6 (47365958713137) box12112_4_gram423 box12112_4_gram424
private theorem box12112_4_gram422_checked : box12112_4_gram422.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram421_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram422_run box12112_4_gram422_left_eq box12112_4_gram422_right_eq box12112_4_gram423_checked box12112_4_gram424_checked

private def box12112_4_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram421_right.bind (run row12112Orientation.signs 20 0x61546483548384536582439143818461546164809386538682638163658263826182518286328132))).map Grid.toRows)
private def box12112_4_gram425_run0 : Option (Grid 12) := box12112_4_gram425_run0Rows.map Grid.ofRows
private theorem box12112_4_gram425_run0_eq : (box12112_4_gram421_right.bind (run row12112Orientation.signs 20 0x61546483548384536582439143818461546164809386538682638163658263826182518286328132)) = box12112_4_gram425_run0 := by decide +kernel

private theorem box12112_4_gram425_run : box12112_4_gram421_right.bind (run row12112Orientation.signs 20 0x61546483548384536582439143818461546164809386538682638163658263826182518286328132) = box12112_4_gram425_run0 :=
  box12112_4_gram425_run0_eq

def box12112_4_gram425 : Tree 12 := .close 20 0x61546483548384536582439143818461546164809386538682638163658263826182518286328132
private theorem box12112_4_gram425_checked : box12112_4_gram425.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram421_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram425_run (by decide +kernel)

def box12112_4_gram421 : Tree 12 := .split 12 0x8690907170639162768391639362b1629062613260326130 2 8 (-86612758542121) box12112_4_gram422 box12112_4_gram425
private theorem box12112_4_gram421_checked : box12112_4_gram421.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram411_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram421_run box12112_4_gram421_left_eq box12112_4_gram421_right_eq box12112_4_gram422_checked box12112_4_gram425_checked

def box12112_4_gram411 : Tree 12 := .split 2 0x92717283 3 6 (35262457621391) box12112_4_gram412 box12112_4_gram421
private theorem box12112_4_gram411_checked : box12112_4_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram410_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram411_run box12112_4_gram411_left_eq box12112_4_gram411_right_eq box12112_4_gram412_checked box12112_4_gram421_checked

private def box12112_4_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram410_right.bind (run row12112Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12112_4_gram426_run0 : Option (Grid 12) := box12112_4_gram426_run0Rows.map Grid.ofRows
private theorem box12112_4_gram426_run0_eq : (box12112_4_gram410_right.bind (run row12112Orientation.signs 2 0x86528632)) = box12112_4_gram426_run0 := by decide +kernel

private theorem box12112_4_gram426_run : box12112_4_gram410_right.bind (run row12112Orientation.signs 2 0x86528632) = box12112_4_gram426_run0 :=
  box12112_4_gram426_run0_eq

def box12112_4_gram426 : Tree 12 := .close 2 0x86528632
private theorem box12112_4_gram426_checked : box12112_4_gram426.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram410_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram426_run (by decide +kernel)

def box12112_4_gram410 : Tree 12 := .split 4 0x5132512050626032 2 8 (-62993015669376) box12112_4_gram411 box12112_4_gram426
private theorem box12112_4_gram410_checked : box12112_4_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram409_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram410_run box12112_4_gram410_left_eq box12112_4_gram410_right_eq box12112_4_gram411_checked box12112_4_gram426_checked

private def box12112_4_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram409_right.bind (run row12112Orientation.signs 16 0x9162917090219062513292715120826572637063506286526532613260326130))).map Grid.toRows)
private def box12112_4_gram427_run0 : Option (Grid 12) := box12112_4_gram427_run0Rows.map Grid.ofRows
private theorem box12112_4_gram427_run0_eq : (box12112_4_gram409_right.bind (run row12112Orientation.signs 16 0x9162917090219062513292715120826572637063506286526532613260326130)) = box12112_4_gram427_run0 := by decide +kernel

private theorem box12112_4_gram427_run : box12112_4_gram409_right.bind (run row12112Orientation.signs 16 0x9162917090219062513292715120826572637063506286526532613260326130) = box12112_4_gram427_run0 :=
  box12112_4_gram427_run0_eq

private def box12112_4_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram427_run0 0 0 2 8 (-73312596549975) false).map Grid.toRows)
private def box12112_4_gram427_left : Option (Grid 12) := box12112_4_gram427_leftRows.map Grid.ofRows
private theorem box12112_4_gram427_left_eq : splitChild? row12112Orientation.signs box12112_4_gram427_run0 0 0 2 8 (-73312596549975) false = box12112_4_gram427_left := by decide +kernel

private def box12112_4_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram427_run0 0 0 2 8 (-73312596549975) true).map Grid.toRows)
private def box12112_4_gram427_right : Option (Grid 12) := box12112_4_gram427_rightRows.map Grid.ofRows
private theorem box12112_4_gram427_right_eq : splitChild? row12112Orientation.signs box12112_4_gram427_run0 0 0 2 8 (-73312596549975) true = box12112_4_gram427_right := by decide +kernel

private def box12112_4_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram427_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_4_gram428_run0 : Option (Grid 12) := box12112_4_gram428_run0Rows.map Grid.ofRows
private theorem box12112_4_gram428_run0_eq : (box12112_4_gram427_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_4_gram428_run0 := by decide +kernel

private theorem box12112_4_gram428_run : box12112_4_gram427_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_4_gram428_run0 :=
  box12112_4_gram428_run0_eq

private def box12112_4_gram428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram428_run0 0 0 3 6 (83676461988377) false).map Grid.toRows)
private def box12112_4_gram428_left : Option (Grid 12) := box12112_4_gram428_leftRows.map Grid.ofRows
private theorem box12112_4_gram428_left_eq : splitChild? row12112Orientation.signs box12112_4_gram428_run0 0 0 3 6 (83676461988377) false = box12112_4_gram428_left := by decide +kernel

private def box12112_4_gram428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_4_gram428_run0 0 0 3 6 (83676461988377) true).map Grid.toRows)
private def box12112_4_gram428_right : Option (Grid 12) := box12112_4_gram428_rightRows.map Grid.ofRows
private theorem box12112_4_gram428_right_eq : splitChild? row12112Orientation.signs box12112_4_gram428_run0 0 0 3 6 (83676461988377) true = box12112_4_gram428_right := by decide +kernel

private def box12112_4_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram428_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2617261426143216430423042964096619476834031432186906430423042109071403143217063b172b1324391b120b1a4a1947683b2637263b0639362916261326032))).map Grid.toRows)
private def box12112_4_gram429_run0 : Option (Grid 12) := box12112_4_gram429_run0Rows.map Grid.ofRows
private theorem box12112_4_gram429_run0_eq : (box12112_4_gram428_left.bind (run row12112Orientation.signs 32 0xb172b142b432b2617261426143216430423042964096619476834031432186906430423042109071403143217063b172b1324391b120b1a4a1947683b2637263b0639362916261326032)) = box12112_4_gram429_run0 := by decide +kernel

private def box12112_4_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram429_run0.bind (run row12112Orientation.signs 5 0xb172b142b432b2617261))).map Grid.toRows)
private def box12112_4_gram429_run32 : Option (Grid 12) := box12112_4_gram429_run32Rows.map Grid.ofRows
private theorem box12112_4_gram429_run32_eq : (box12112_4_gram429_run0.bind (run row12112Orientation.signs 5 0xb172b142b432b2617261)) = box12112_4_gram429_run32 := by decide +kernel

private theorem box12112_4_gram429_run : box12112_4_gram428_left.bind (run row12112Orientation.signs 37 0xb172b142b432b2617261426143216430423042964096619476834031432186906430423042109071403143217063b172b1324391b120b1a4a1947683b2637263b0639362916261326032) = box12112_4_gram429_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb172b142b432b2617261426143216430423042964096619476834031432186906430423042109071403143217063b172b1324391b120b1a4a1947683b2637263b0639362916261326032 box12112_4_gram429_run0_eq (box12112_4_gram429_run32_eq)

def box12112_4_gram429 : Tree 12 := .close 37 0xb172b142b432b2617261426143216430423042964096619476834031432186906430423042109071403143217063b172b1324391b120b1a4a1947683b2637263b0639362916261326032
private theorem box12112_4_gram429_checked : box12112_4_gram429.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram428_left = true :=
  Tree.checkToFrom_close_eq box12112_4_gram429_run (by decide +kernel)

private def box12112_4_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram428_right.bind (run row12112Orientation.signs 32 0xb241b42142304296b172b4326432403143214296b263b3726430423042104031432172807285b2637263706343917521b120b1a4a19476837263b0639362916261326032))).map Grid.toRows)
private def box12112_4_gram430_run0 : Option (Grid 12) := box12112_4_gram430_run0Rows.map Grid.ofRows
private theorem box12112_4_gram430_run0_eq : (box12112_4_gram428_right.bind (run row12112Orientation.signs 32 0xb241b42142304296b172b4326432403143214296b263b3726430423042104031432172807285b2637263706343917521b120b1a4a19476837263b0639362916261326032)) = box12112_4_gram430_run0 := by decide +kernel

private def box12112_4_gram430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram430_run0.bind (run row12112Orientation.signs 2 0xb241b421))).map Grid.toRows)
private def box12112_4_gram430_run32 : Option (Grid 12) := box12112_4_gram430_run32Rows.map Grid.ofRows
private theorem box12112_4_gram430_run32_eq : (box12112_4_gram430_run0.bind (run row12112Orientation.signs 2 0xb241b421)) = box12112_4_gram430_run32 := by decide +kernel

private theorem box12112_4_gram430_run : box12112_4_gram428_right.bind (run row12112Orientation.signs 34 0xb241b42142304296b172b4326432403143214296b263b3726430423042104031432172807285b2637263706343917521b120b1a4a19476837263b0639362916261326032) = box12112_4_gram430_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb241b42142304296b172b4326432403143214296b263b3726430423042104031432172807285b2637263706343917521b120b1a4a19476837263b0639362916261326032 box12112_4_gram430_run0_eq (box12112_4_gram430_run32_eq)

def box12112_4_gram430 : Tree 12 := .close 34 0xb241b42142304296b172b4326432403143214296b263b3726430423042104031432172807285b2637263706343917521b120b1a4a19476837263b0639362916261326032
private theorem box12112_4_gram430_checked : box12112_4_gram430.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram428_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram430_run (by decide +kernel)

def box12112_4_gram428 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (83676461988377) box12112_4_gram429 box12112_4_gram430
private theorem box12112_4_gram428_checked : box12112_4_gram428.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram427_left = true :=
  Tree.checkToFrom_split_eq box12112_4_gram428_run box12112_4_gram428_left_eq box12112_4_gram428_right_eq box12112_4_gram429_checked box12112_4_gram430_checked

private def box12112_4_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_4_gram427_right.bind (run row12112Orientation.signs 2 0x86328620))).map Grid.toRows)
private def box12112_4_gram431_run0 : Option (Grid 12) := box12112_4_gram431_run0Rows.map Grid.ofRows
private theorem box12112_4_gram431_run0_eq : (box12112_4_gram427_right.bind (run row12112Orientation.signs 2 0x86328620)) = box12112_4_gram431_run0 := by decide +kernel

private theorem box12112_4_gram431_run : box12112_4_gram427_right.bind (run row12112Orientation.signs 2 0x86328620) = box12112_4_gram431_run0 :=
  box12112_4_gram431_run0_eq

def box12112_4_gram431 : Tree 12 := .close 2 0x86328620
private theorem box12112_4_gram431_checked : box12112_4_gram431.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram427_right = true :=
  Tree.checkToFrom_close_eq box12112_4_gram431_run (by decide +kernel)

def box12112_4_gram427 : Tree 12 := .split 16 0x9162917090219062513292715120826572637063506286526532613260326130 2 8 (-73312596549975) box12112_4_gram428 box12112_4_gram431
private theorem box12112_4_gram427_checked : box12112_4_gram427.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram409_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram427_run box12112_4_gram427_left_eq box12112_4_gram427_right_eq box12112_4_gram428_checked box12112_4_gram431_checked

def box12112_4_gram409 : Tree 12 := .split 15 0x321086526532213032102130321021303210213032102130321042537230 3 6 (59469459804884) box12112_4_gram410 box12112_4_gram427
private theorem box12112_4_gram409_checked : box12112_4_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram409_run box12112_4_gram409_left_eq box12112_4_gram409_right_eq box12112_4_gram410_checked box12112_4_gram427_checked

def box12112_4_gram377 : Tree 12 := .split 0 0x0 2 3 (82416647891463) box12112_4_gram378 box12112_4_gram409
theorem box12112_4_gram377_checked : box12112_4_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_4_gram267_right = true :=
  Tree.checkToFrom_split_eq box12112_4_gram377_run box12112_4_gram377_left_eq box12112_4_gram377_right_eq box12112_4_gram378_checked box12112_4_gram409_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
