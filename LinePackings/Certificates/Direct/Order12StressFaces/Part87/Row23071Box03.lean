module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23071_3_start : Option (Grid 12) := box23071_3_startRows.map Grid.ofRows
private theorem box23071_3_start_eq : (some (angleStart row23071Pattern row23071Cuts (206373934487043, 206743370393976))) = box23071_3_start := by decide +kernel

private def box23071_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_3_start.bind (run row23071Orientation.signs 15 0x7385548121303210a5b785b7a587a287b275a0642153a062649021303210))).map Grid.toRows)
private def box23071_3_gram0_run0 : Option (Grid 12) := box23071_3_gram0_run0Rows.map Grid.ofRows
private theorem box23071_3_gram0_run0_eq : (box23071_3_start.bind (run row23071Orientation.signs 15 0x7385548121303210a5b785b7a587a287b275a0642153a062649021303210)) = box23071_3_gram0_run0 := by decide +kernel

private theorem box23071_3_gram0_run : box23071_3_start.bind (run row23071Orientation.signs 15 0x7385548121303210a5b785b7a587a287b275a0642153a062649021303210) = box23071_3_gram0_run0 :=
  box23071_3_gram0_run0_eq

private def box23071_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_3_gram0_run0 0 0 2 11 (97716260934052) false).map Grid.toRows)
private def box23071_3_gram0_left : Option (Grid 12) := box23071_3_gram0_leftRows.map Grid.ofRows
private theorem box23071_3_gram0_left_eq : splitChild? row23071Orientation.signs box23071_3_gram0_run0 0 0 2 11 (97716260934052) false = box23071_3_gram0_left := by decide +kernel

private def box23071_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_3_gram0_run0 0 0 2 11 (97716260934052) true).map Grid.toRows)
private def box23071_3_gram0_right : Option (Grid 12) := box23071_3_gram0_rightRows.map Grid.ofRows
private theorem box23071_3_gram0_right_eq : splitChild? row23071Orientation.signs box23071_3_gram0_run0 0 0 2 11 (97716260934052) true = box23071_3_gram0_right := by decide +kernel

private def box23071_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_3_gram0_left.bind (run row23071Orientation.signs 23 0x824184212130321082b782a7a28742a6218442812130321082baa2b782a7b28742a682baa2b782a7a27321533210))).map Grid.toRows)
private def box23071_3_gram1_run0 : Option (Grid 12) := box23071_3_gram1_run0Rows.map Grid.ofRows
private theorem box23071_3_gram1_run0_eq : (box23071_3_gram0_left.bind (run row23071Orientation.signs 23 0x824184212130321082b782a7a28742a6218442812130321082baa2b782a7b28742a682baa2b782a7a27321533210)) = box23071_3_gram1_run0 := by decide +kernel

private theorem box23071_3_gram1_run : box23071_3_gram0_left.bind (run row23071Orientation.signs 23 0x824184212130321082b782a7a28742a6218442812130321082baa2b782a7b28742a682baa2b782a7a27321533210) = box23071_3_gram1_run0 :=
  box23071_3_gram1_run0_eq

def box23071_3_gram1 : Tree 12 := .close 23 0x824184212130321082b782a7a28742a6218442812130321082baa2b782a7b28742a682baa2b782a7a27321533210
private theorem box23071_3_gram1_checked : box23071_3_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box23071_3_gram1_run (by decide +kernel)

private def box23071_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_3_gram0_right.bind (run row23071Orientation.signs 20 0x4281502121303210b4a5215376a2a0725462428165402130321082b742a6a2b52153502121303210))).map Grid.toRows)
private def box23071_3_gram2_run0 : Option (Grid 12) := box23071_3_gram2_run0Rows.map Grid.ofRows
private theorem box23071_3_gram2_run0_eq : (box23071_3_gram0_right.bind (run row23071Orientation.signs 20 0x4281502121303210b4a5215376a2a0725462428165402130321082b742a6a2b52153502121303210)) = box23071_3_gram2_run0 := by decide +kernel

private theorem box23071_3_gram2_run : box23071_3_gram0_right.bind (run row23071Orientation.signs 20 0x4281502121303210b4a5215376a2a0725462428165402130321082b742a6a2b52153502121303210) = box23071_3_gram2_run0 :=
  box23071_3_gram2_run0_eq

private def box23071_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_3_gram2_run0 0 0 0 7 (134821817091671) false).map Grid.toRows)
private def box23071_3_gram2_left : Option (Grid 12) := box23071_3_gram2_leftRows.map Grid.ofRows
private theorem box23071_3_gram2_left_eq : splitChild? row23071Orientation.signs box23071_3_gram2_run0 0 0 0 7 (134821817091671) false = box23071_3_gram2_left := by decide +kernel

private def box23071_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_3_gram2_run0 0 0 0 7 (134821817091671) true).map Grid.toRows)
private def box23071_3_gram2_right : Option (Grid 12) := box23071_3_gram2_rightRows.map Grid.ofRows
private theorem box23071_3_gram2_right_eq : splitChild? row23071Orientation.signs box23071_3_gram2_run0 0 0 0 7 (134821817091671) true = box23071_3_gram2_right := by decide +kernel

private def box23071_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_3_gram2_left.bind (run row23071Orientation.signs 5 0xa08770a4a07280727460))).map Grid.toRows)
private def box23071_3_gram3_run0 : Option (Grid 12) := box23071_3_gram3_run0Rows.map Grid.ofRows
private theorem box23071_3_gram3_run0_eq : (box23071_3_gram2_left.bind (run row23071Orientation.signs 5 0xa08770a4a07280727460)) = box23071_3_gram3_run0 := by decide +kernel

private theorem box23071_3_gram3_run : box23071_3_gram2_left.bind (run row23071Orientation.signs 5 0xa08770a4a07280727460) = box23071_3_gram3_run0 :=
  box23071_3_gram3_run0_eq

def box23071_3_gram3 : Tree 12 := .close 5 0xa08770a4a07280727460
private theorem box23071_3_gram3_checked : box23071_3_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_3_gram3_run (by decide +kernel)

private theorem box23071_3_gram4_run : box23071_3_gram2_right.bind (run row23071Orientation.signs 0 0x0) = box23071_3_gram2_right :=
  run_from_zero row23071Orientation.signs 0 box23071_3_gram2_right

private def box23071_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_3_gram2_right 0 0 2 11 (136001090664688) false).map Grid.toRows)
private def box23071_3_gram4_left : Option (Grid 12) := box23071_3_gram4_leftRows.map Grid.ofRows
private theorem box23071_3_gram4_left_eq : splitChild? row23071Orientation.signs box23071_3_gram2_right 0 0 2 11 (136001090664688) false = box23071_3_gram4_left := by decide +kernel

private def box23071_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_3_gram2_right 0 0 2 11 (136001090664688) true).map Grid.toRows)
private def box23071_3_gram4_right : Option (Grid 12) := box23071_3_gram4_rightRows.map Grid.ofRows
private theorem box23071_3_gram4_right_eq : splitChild? row23071Orientation.signs box23071_3_gram2_right 0 0 2 11 (136001090664688) true = box23071_3_gram4_right := by decide +kernel

private def box23071_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_3_gram4_left.bind (run row23071Orientation.signs 17 0x42b642b5b475b462546274bab4a742a6748565a4b46254626490605242a6a2b565b2))).map Grid.toRows)
private def box23071_3_gram5_run0 : Option (Grid 12) := box23071_3_gram5_run0Rows.map Grid.ofRows
private theorem box23071_3_gram5_run0_eq : (box23071_3_gram4_left.bind (run row23071Orientation.signs 17 0x42b642b5b475b462546274bab4a742a6748565a4b46254626490605242a6a2b565b2)) = box23071_3_gram5_run0 := by decide +kernel

private theorem box23071_3_gram5_run : box23071_3_gram4_left.bind (run row23071Orientation.signs 17 0x42b642b5b475b462546274bab4a742a6748565a4b46254626490605242a6a2b565b2) = box23071_3_gram5_run0 :=
  box23071_3_gram5_run0_eq

def box23071_3_gram5 : Tree 12 := .close 17 0x42b642b5b475b462546274bab4a742a6748565a4b46254626490605242a6a2b565b2
private theorem box23071_3_gram5_checked : box23071_3_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box23071_3_gram5_run (by decide +kernel)

private def box23071_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_3_gram4_right.bind (run row23071Orientation.signs 18 0xa432432132a02130a3b832b7a0b7b38742a6a076a2b5b37576b273b270b2b072b352b052))).map Grid.toRows)
private def box23071_3_gram6_run0 : Option (Grid 12) := box23071_3_gram6_run0Rows.map Grid.ofRows
private theorem box23071_3_gram6_run0_eq : (box23071_3_gram4_right.bind (run row23071Orientation.signs 18 0xa432432132a02130a3b832b7a0b7b38742a6a076a2b5b37576b273b270b2b072b352b052)) = box23071_3_gram6_run0 := by decide +kernel

private theorem box23071_3_gram6_run : box23071_3_gram4_right.bind (run row23071Orientation.signs 18 0xa432432132a02130a3b832b7a0b7b38742a6a076a2b5b37576b273b270b2b072b352b052) = box23071_3_gram6_run0 :=
  box23071_3_gram6_run0_eq

def box23071_3_gram6 : Tree 12 := .close 18 0xa432432132a02130a3b832b7a0b7b38742a6a076a2b5b37576b273b270b2b072b352b052
private theorem box23071_3_gram6_checked : box23071_3_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box23071_3_gram6_run (by decide +kernel)

def box23071_3_gram4 : Tree 12 := .split 0 0x0 2 11 (136001090664688) box23071_3_gram5 box23071_3_gram6
private theorem box23071_3_gram4_checked : box23071_3_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box23071_3_gram4_run box23071_3_gram4_left_eq box23071_3_gram4_right_eq box23071_3_gram5_checked box23071_3_gram6_checked

def box23071_3_gram2 : Tree 12 := .split 20 0x4281502121303210b4a5215376a2a0725462428165402130321082b742a6a2b52153502121303210 0 7 (134821817091671) box23071_3_gram3 box23071_3_gram4
private theorem box23071_3_gram2_checked : box23071_3_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_3_gram2_run box23071_3_gram2_left_eq box23071_3_gram2_right_eq box23071_3_gram3_checked box23071_3_gram4_checked

def box23071_3_gram0 : Tree 12 := .split 15 0x7385548121303210a5b785b7a587a287b275a0642153a062649021303210 2 11 (97716260934052) box23071_3_gram1 box23071_3_gram2
private theorem box23071_3_gram0_checked : box23071_3_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_3_start = true :=
  Tree.checkToFrom_split_eq box23071_3_gram0_run box23071_3_gram0_left_eq box23071_3_gram0_right_eq box23071_3_gram1_checked box23071_3_gram2_checked

def box23071_3 : CoherenceTree 12 := .box box23071_3_gram0

theorem box23071_3_checked : box23071_3.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23071_3_gram0)
    box23071_3_start_eq box23071_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
