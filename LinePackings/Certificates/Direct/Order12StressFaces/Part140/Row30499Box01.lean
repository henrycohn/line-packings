module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box30499_1_start : Option (Grid 12) := box30499_1_startRows.map Grid.ofRows
private theorem box30499_1_start_eq : (some (angleStart row30499Pattern row30499Cuts (205265626766245, 206004498580110))) = box30499_1_start := by decide +kernel

private def box30499_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_1_start.bind (run row30499Orientation.signs 9 0x70a2a07295b765b742a7b49770a6a082a062))).map Grid.toRows)
private def box30499_1_gram0_run0 : Option (Grid 12) := box30499_1_gram0_run0Rows.map Grid.ofRows
private theorem box30499_1_gram0_run0_eq : (box30499_1_start.bind (run row30499Orientation.signs 9 0x70a2a07295b765b742a7b49770a6a082a062)) = box30499_1_gram0_run0 := by decide +kernel

private theorem box30499_1_gram0_run : box30499_1_start.bind (run row30499Orientation.signs 9 0x70a2a07295b765b742a7b49770a6a082a062) = box30499_1_gram0_run0 :=
  box30499_1_gram0_run0_eq

private def box30499_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_1_gram0_run0 0 0 5 10 (82121666263934) false).map Grid.toRows)
private def box30499_1_gram0_left : Option (Grid 12) := box30499_1_gram0_leftRows.map Grid.ofRows
private theorem box30499_1_gram0_left_eq : splitChild? row30499Orientation.signs box30499_1_gram0_run0 0 0 5 10 (82121666263934) false = box30499_1_gram0_left := by decide +kernel

private def box30499_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_1_gram0_run0 0 0 5 10 (82121666263934) true).map Grid.toRows)
private def box30499_1_gram0_right : Option (Grid 12) := box30499_1_gram0_rightRows.map Grid.ofRows
private theorem box30499_1_gram0_right_eq : splitChild? row30499Orientation.signs box30499_1_gram0_run0 0 0 5 10 (82121666263934) true = box30499_1_gram0_right := by decide +kernel

private def box30499_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_1_gram0_left.bind (run row30499Orientation.signs 21 0x917571b491a47194a15475a2a54195b754b7a975b175917575a2a152a5417120a152215054b775a250a2))).map Grid.toRows)
private def box30499_1_gram1_run0 : Option (Grid 12) := box30499_1_gram1_run0Rows.map Grid.ofRows
private theorem box30499_1_gram1_run0_eq : (box30499_1_gram0_left.bind (run row30499Orientation.signs 21 0x917571b491a47194a15475a2a54195b754b7a975b175917575a2a152a5417120a152215054b775a250a2)) = box30499_1_gram1_run0 := by decide +kernel

private theorem box30499_1_gram1_run : box30499_1_gram0_left.bind (run row30499Orientation.signs 21 0x917571b491a47194a15475a2a54195b754b7a975b175917575a2a152a5417120a152215054b775a250a2) = box30499_1_gram1_run0 :=
  box30499_1_gram1_run0_eq

def box30499_1_gram1 : Tree 12 := .close 21 0x917571b491a47194a15475a2a54195b754b7a975b175917575a2a152a5417120a152215054b775a250a2
private theorem box30499_1_gram1_checked : box30499_1_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box30499_1_gram1_run (by decide +kernel)

private def box30499_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_1_gram0_right.bind (run row30499Orientation.signs 6 0xb0a2b052ba75b26565a250a2))).map Grid.toRows)
private def box30499_1_gram2_run0 : Option (Grid 12) := box30499_1_gram2_run0Rows.map Grid.ofRows
private theorem box30499_1_gram2_run0_eq : (box30499_1_gram0_right.bind (run row30499Orientation.signs 6 0xb0a2b052ba75b26565a250a2)) = box30499_1_gram2_run0 := by decide +kernel

private theorem box30499_1_gram2_run : box30499_1_gram0_right.bind (run row30499Orientation.signs 6 0xb0a2b052ba75b26565a250a2) = box30499_1_gram2_run0 :=
  box30499_1_gram2_run0_eq

private def box30499_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_1_gram2_run0 0 0 5 10 (114230029431946) false).map Grid.toRows)
private def box30499_1_gram2_left : Option (Grid 12) := box30499_1_gram2_leftRows.map Grid.ofRows
private theorem box30499_1_gram2_left_eq : splitChild? row30499Orientation.signs box30499_1_gram2_run0 0 0 5 10 (114230029431946) false = box30499_1_gram2_left := by decide +kernel

private def box30499_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_1_gram2_run0 0 0 5 10 (114230029431946) true).map Grid.toRows)
private def box30499_1_gram2_right : Option (Grid 12) := box30499_1_gram2_rightRows.map Grid.ofRows
private theorem box30499_1_gram2_right_eq : splitChild? row30499Orientation.signs box30499_1_gram2_run0 0 0 5 10 (114230029431946) true = box30499_1_gram2_right := by decide +kernel

private def box30499_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_1_gram2_left.bind (run row30499Orientation.signs 32 0xa240421040a6a0b460a4a054b0a24051504121506430541040ba50a85497ba754375b065a0b4806386a2b0a275624051504140ba95b7549782a5ba75b075b26575a265a2))).map Grid.toRows)
private def box30499_1_gram3_run0 : Option (Grid 12) := box30499_1_gram3_run0Rows.map Grid.ofRows
private theorem box30499_1_gram3_run0_eq : (box30499_1_gram2_left.bind (run row30499Orientation.signs 32 0xa240421040a6a0b460a4a054b0a24051504121506430541040ba50a85497ba754375b065a0b4806386a2b0a275624051504140ba95b7549782a5ba75b075b26575a265a2)) = box30499_1_gram3_run0 := by decide +kernel

private def box30499_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_1_gram3_run0.bind (run row30499Orientation.signs 2 0xa2404210))).map Grid.toRows)
private def box30499_1_gram3_run32 : Option (Grid 12) := box30499_1_gram3_run32Rows.map Grid.ofRows
private theorem box30499_1_gram3_run32_eq : (box30499_1_gram3_run0.bind (run row30499Orientation.signs 2 0xa2404210)) = box30499_1_gram3_run32 := by decide +kernel

private theorem box30499_1_gram3_run : box30499_1_gram2_left.bind (run row30499Orientation.signs 34 0xa240421040a6a0b460a4a054b0a24051504121506430541040ba50a85497ba754375b065a0b4806386a2b0a275624051504140ba95b7549782a5ba75b075b26575a265a2) = box30499_1_gram3_run32 :=
  run_from_eq row30499Orientation.signs 32 2 0xa240421040a6a0b460a4a054b0a24051504121506430541040ba50a85497ba754375b065a0b4806386a2b0a275624051504140ba95b7549782a5ba75b075b26575a265a2 box30499_1_gram3_run0_eq (box30499_1_gram3_run32_eq)

def box30499_1_gram3 : Tree 12 := .close 34 0xa240421040a6a0b460a4a054b0a24051504121506430541040ba50a85497ba754375b065a0b4806386a2b0a275624051504140ba95b7549782a5ba75b075b26575a265a2
private theorem box30499_1_gram3_checked : box30499_1_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box30499_1_gram3_run (by decide +kernel)

private def box30499_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_1_gram2_right.bind (run row30499Orientation.signs 10 0xb0a4b0524051504140ba54b7b7a5b2a550a2ba52))).map Grid.toRows)
private def box30499_1_gram4_run0 : Option (Grid 12) := box30499_1_gram4_run0Rows.map Grid.ofRows
private theorem box30499_1_gram4_run0_eq : (box30499_1_gram2_right.bind (run row30499Orientation.signs 10 0xb0a4b0524051504140ba54b7b7a5b2a550a2ba52)) = box30499_1_gram4_run0 := by decide +kernel

private theorem box30499_1_gram4_run : box30499_1_gram2_right.bind (run row30499Orientation.signs 10 0xb0a4b0524051504140ba54b7b7a5b2a550a2ba52) = box30499_1_gram4_run0 :=
  box30499_1_gram4_run0_eq

def box30499_1_gram4 : Tree 12 := .close 10 0xb0a4b0524051504140ba54b7b7a5b2a550a2ba52
private theorem box30499_1_gram4_checked : box30499_1_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30499_1_gram4_run (by decide +kernel)

def box30499_1_gram2 : Tree 12 := .split 6 0xb0a2b052ba75b26565a250a2 5 10 (114230029431946) box30499_1_gram3 box30499_1_gram4
private theorem box30499_1_gram2_checked : box30499_1_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_1_gram2_run box30499_1_gram2_left_eq box30499_1_gram2_right_eq box30499_1_gram3_checked box30499_1_gram4_checked

def box30499_1_gram0 : Tree 12 := .split 9 0x70a2a07295b765b742a7b49770a6a082a062 5 10 (82121666263934) box30499_1_gram1 box30499_1_gram2
private theorem box30499_1_gram0_checked : box30499_1_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_1_start = true :=
  Tree.checkToFrom_split_eq box30499_1_gram0_run box30499_1_gram0_left_eq box30499_1_gram0_right_eq box30499_1_gram1_checked box30499_1_gram2_checked

def box30499_1 : CoherenceTree 12 := .box box30499_1_gram0

theorem box30499_1_checked : box30499_1.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box30499_1_gram0)
    box30499_1_start_eq box30499_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
