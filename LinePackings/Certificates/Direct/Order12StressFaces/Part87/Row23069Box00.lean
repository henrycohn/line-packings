module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23069Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23069 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23069_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23069Pattern row23069Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box23069_0_start : Option (Grid 12) := box23069_0_startRows.map Grid.ofRows
private theorem box23069_0_start_eq : (some (angleStart row23069Pattern row23069Cuts (203787883138514, 205265626766245))) = box23069_0_start := by decide +kernel

private def box23069_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_0_start.bind (run row23069Orientation.signs 32 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a77485a273215321303210a3b8b3a8a2302130a3b8b3a887a3b0a3b97321533210a3b8b3a8215380512130a3b8b3a895b7b375a3754375a0645064a06254813270))).map Grid.toRows)
private def box23069_0_gram0_run0 : Option (Grid 12) := box23069_0_gram0_run0Rows.map Grid.ofRows
private theorem box23069_0_gram0_run0_eq : (box23069_0_start.bind (run row23069Orientation.signs 32 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a77485a273215321303210a3b8b3a8a2302130a3b8b3a887a3b0a3b97321533210a3b8b3a8215380512130a3b8b3a895b7b375a3754375a0645064a06254813270)) = box23069_0_gram0_run0 := by decide +kernel

private def box23069_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_0_gram0_run0.bind (run row23069Orientation.signs 20 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a7))).map Grid.toRows)
private def box23069_0_gram0_run32 : Option (Grid 12) := box23069_0_gram0_run32Rows.map Grid.ofRows
private theorem box23069_0_gram0_run32_eq : (box23069_0_gram0_run0.bind (run row23069Orientation.signs 20 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a7)) = box23069_0_gram0_run32 := by decide +kernel

private theorem box23069_0_gram0_run : box23069_0_start.bind (run row23069Orientation.signs 52 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a77485a273215321303210a3b8b3a8a2302130a3b8b3a887a3b0a3b97321533210a3b8b3a8215380512130a3b8b3a895b7b375a3754375a0645064a06254813270) = box23069_0_gram0_run32 :=
  run_from_eq row23069Orientation.signs 32 20 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a77485a273215321303210a3b8b3a8a2302130a3b8b3a887a3b0a3b97321533210a3b8b3a8215380512130a3b8b3a895b7b375a3754375a0645064a06254813270 box23069_0_gram0_run0_eq (box23069_0_gram0_run32_eq)

private def box23069_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_0_gram0_run32 0 0 9 10 (86589318204879) false).map Grid.toRows)
private def box23069_0_gram0_left : Option (Grid 12) := box23069_0_gram0_leftRows.map Grid.ofRows
private theorem box23069_0_gram0_left_eq : splitChild? row23069Orientation.signs box23069_0_gram0_run32 0 0 9 10 (86589318204879) false = box23069_0_gram0_left := by decide +kernel

private def box23069_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23069Orientation.signs box23069_0_gram0_run32 0 0 9 10 (86589318204879) true).map Grid.toRows)
private def box23069_0_gram0_right : Option (Grid 12) := box23069_0_gram0_rightRows.map Grid.ofRows
private theorem box23069_0_gram0_right_eq : splitChild? row23069Orientation.signs box23069_0_gram0_run32 0 0 9 10 (86589318204879) true = box23069_0_gram0_right := by decide +kernel

private def box23069_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_0_gram0_left.bind (run row23069Orientation.signs 32 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754b173546242312130321042a7437571848754215354624231a1302130719461939183a2739853321074a963a942a795b698b3b9a3a27321536352b96021303210))).map Grid.toRows)
private def box23069_0_gram1_run0 : Option (Grid 12) := box23069_0_gram1_run0Rows.map Grid.ofRows
private theorem box23069_0_gram1_run0_eq : (box23069_0_gram0_left.bind (run row23069Orientation.signs 32 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754b173546242312130321042a7437571848754215354624231a1302130719461939183a2739853321074a963a942a795b698b3b9a3a27321536352b96021303210)) = box23069_0_gram1_run0 := by decide +kernel

private def box23069_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_0_gram1_run0.bind (run row23069Orientation.signs 32 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754))).map Grid.toRows)
private def box23069_0_gram1_run32 : Option (Grid 12) := box23069_0_gram1_run32Rows.map Grid.ofRows
private theorem box23069_0_gram1_run32_eq : (box23069_0_gram1_run0.bind (run row23069Orientation.signs 32 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754)) = box23069_0_gram1_run32 := by decide +kernel

private theorem box23069_0_gram1_run : box23069_0_gram0_left.bind (run row23069Orientation.signs 64 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754b173546242312130321042a7437571848754215354624231a1302130719461939183a2739853321074a963a942a795b698b3b9a3a27321536352b96021303210) = box23069_0_gram1_run32 :=
  run_from_eq row23069Orientation.signs 32 32 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754b173546242312130321042a7437571848754215354624231a1302130719461939183a2739853321074a963a942a795b698b3b9a3a27321536352b96021303210 box23069_0_gram1_run0_eq (box23069_0_gram1_run32_eq)

def box23069_0_gram1 : Tree 12 := .close 64 0x81baa1b8b1a881b77185b17571a4a16487a181baa1b8b1a861b5a1857185b17571a4a164a5b387a1a541a1b8b1a861b5b17571a4a164a1b861b5b17571848754b173546242312130321042a7437571848754215354624231a1302130719461939183a2739853321074a963a942a795b698b3b9a3a27321536352b96021303210
private theorem box23069_0_gram1_checked : box23069_0_gram1.checkToFrom row23069Orientation.signs (fun _ => false) box23069_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box23069_0_gram1_run (by decide +kernel)

private def box23069_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23069_0_gram0_right.bind (run row23069Orientation.signs 7 0xa320a29792a4a094a974a2734231))).map Grid.toRows)
private def box23069_0_gram2_run0 : Option (Grid 12) := box23069_0_gram2_run0Rows.map Grid.ofRows
private theorem box23069_0_gram2_run0_eq : (box23069_0_gram0_right.bind (run row23069Orientation.signs 7 0xa320a29792a4a094a974a2734231)) = box23069_0_gram2_run0 := by decide +kernel

private theorem box23069_0_gram2_run : box23069_0_gram0_right.bind (run row23069Orientation.signs 7 0xa320a29792a4a094a974a2734231) = box23069_0_gram2_run0 :=
  box23069_0_gram2_run0_eq

def box23069_0_gram2 : Tree 12 := .close 7 0xa320a29792a4a094a974a2734231
private theorem box23069_0_gram2_checked : box23069_0_gram2.checkToFrom row23069Orientation.signs (fun _ => false) box23069_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box23069_0_gram2_run (by decide +kernel)

def box23069_0_gram0 : Tree 12 := .split 52 0x71854375b075719470945064875487a3b083a5735462703242316540a23021303210a3b8b3a842a77485a273215321303210a3b8b3a8a2302130a3b8b3a887a3b0a3b97321533210a3b8b3a8215380512130a3b8b3a895b7b375a3754375a0645064a06254813270 9 10 (86589318204879) box23069_0_gram1 box23069_0_gram2
private theorem box23069_0_gram0_checked : box23069_0_gram0.checkToFrom row23069Orientation.signs (fun _ => false) box23069_0_start = true :=
  Tree.checkToFrom_split_eq box23069_0_gram0_run box23069_0_gram0_left_eq box23069_0_gram0_right_eq box23069_0_gram1_checked box23069_0_gram2_checked

def box23069_0 : CoherenceTree 12 := .box box23069_0_gram0

theorem box23069_0_checked : box23069_0.withAngles row23069Pattern row23069Orientation.signs row23069Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23069Pattern) (s := row23069Orientation.signs) (cuts := row23069Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box23069_0_gram0)
    box23069_0_start_eq box23069_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
