module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30499Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30499 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30499_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30499Pattern row30499Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box30499_0_start : Option (Grid 12) := box30499_0_startRows.map Grid.ofRows
private theorem box30499_0_start_eq : (some (angleStart row30499Pattern row30499Cuts (203787883138514, 205265626766245))) = box30499_0_start := by decide +kernel

private def box30499_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_0_start.bind (run row30499Orientation.signs 12 0x70a2a072a5b795b765b754b742a7b49770a68063a082a062))).map Grid.toRows)
private def box30499_0_gram0_run0 : Option (Grid 12) := box30499_0_gram0_run0Rows.map Grid.ofRows
private theorem box30499_0_gram0_run0_eq : (box30499_0_start.bind (run row30499Orientation.signs 12 0x70a2a072a5b795b765b754b742a7b49770a68063a082a062)) = box30499_0_gram0_run0 := by decide +kernel

private theorem box30499_0_gram0_run : box30499_0_start.bind (run row30499Orientation.signs 12 0x70a2a072a5b795b765b754b742a7b49770a68063a082a062) = box30499_0_gram0_run0 :=
  box30499_0_gram0_run0_eq

private def box30499_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_0_gram0_run0 0 0 5 10 (83460457259553) false).map Grid.toRows)
private def box30499_0_gram0_left : Option (Grid 12) := box30499_0_gram0_leftRows.map Grid.ofRows
private theorem box30499_0_gram0_left_eq : splitChild? row30499Orientation.signs box30499_0_gram0_run0 0 0 5 10 (83460457259553) false = box30499_0_gram0_left := by decide +kernel

private def box30499_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_0_gram0_run0 0 0 5 10 (83460457259553) true).map Grid.toRows)
private def box30499_0_gram0_right : Option (Grid 12) := box30499_0_gram0_rightRows.map Grid.ofRows
private theorem box30499_0_gram0_right_eq : splitChild? row30499Orientation.signs box30499_0_gram0_run0 0 0 5 10 (83460457259553) true = box30499_0_gram0_right := by decide +kernel

private def box30499_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_0_gram0_left.bind (run row30499Orientation.signs 17 0x7541712071b954b721a5917591a4a15475a2a15254a1a5417120a1522150a97550a2))).map Grid.toRows)
private def box30499_0_gram1_run0 : Option (Grid 12) := box30499_0_gram1_run0Rows.map Grid.ofRows
private theorem box30499_0_gram1_run0_eq : (box30499_0_gram0_left.bind (run row30499Orientation.signs 17 0x7541712071b954b721a5917591a4a15475a2a15254a1a5417120a1522150a97550a2)) = box30499_0_gram1_run0 := by decide +kernel

private theorem box30499_0_gram1_run : box30499_0_gram0_left.bind (run row30499Orientation.signs 17 0x7541712071b954b721a5917591a4a15475a2a15254a1a5417120a1522150a97550a2) = box30499_0_gram1_run0 :=
  box30499_0_gram1_run0_eq

def box30499_0_gram1 : Tree 12 := .close 17 0x7541712071b954b721a5917591a4a15475a2a15254a1a5417120a1522150a97550a2
private theorem box30499_0_gram1_checked : box30499_0_gram1.checkToFrom row30499Orientation.signs (fun _ => false) box30499_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box30499_0_gram1_run (by decide +kernel)

private def box30499_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_0_gram0_right.bind (run row30499Orientation.signs 6 0xb052405150a8b26565a250a2))).map Grid.toRows)
private def box30499_0_gram2_run0 : Option (Grid 12) := box30499_0_gram2_run0Rows.map Grid.ofRows
private theorem box30499_0_gram2_run0_eq : (box30499_0_gram0_right.bind (run row30499Orientation.signs 6 0xb052405150a8b26565a250a2)) = box30499_0_gram2_run0 := by decide +kernel

private theorem box30499_0_gram2_run : box30499_0_gram0_right.bind (run row30499Orientation.signs 6 0xb052405150a8b26565a250a2) = box30499_0_gram2_run0 :=
  box30499_0_gram2_run0_eq

private def box30499_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_0_gram2_run0 0 0 5 10 (118385746852374) false).map Grid.toRows)
private def box30499_0_gram2_left : Option (Grid 12) := box30499_0_gram2_leftRows.map Grid.ofRows
private theorem box30499_0_gram2_left_eq : splitChild? row30499Orientation.signs box30499_0_gram2_run0 0 0 5 10 (118385746852374) false = box30499_0_gram2_left := by decide +kernel

private def box30499_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30499Orientation.signs box30499_0_gram2_run0 0 0 5 10 (118385746852374) true).map Grid.toRows)
private def box30499_0_gram2_right : Option (Grid 12) := box30499_0_gram2_rightRows.map Grid.ofRows
private theorem box30499_0_gram2_right_eq : splitChild? row30499Orientation.signs box30499_0_gram2_run0 0 0 5 10 (118385746852374) true = box30499_0_gram2_right := by decide +kernel

private def box30499_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_0_gram2_left.bind (run row30499Orientation.signs 25 0x54a0541040ba50a8b075a0b450a44051504140ba50a85497a0b4b0a2a082b052405140ba95b754b782a5ba75b07575a250a2))).map Grid.toRows)
private def box30499_0_gram3_run0 : Option (Grid 12) := box30499_0_gram3_run0Rows.map Grid.ofRows
private theorem box30499_0_gram3_run0_eq : (box30499_0_gram2_left.bind (run row30499Orientation.signs 25 0x54a0541040ba50a8b075a0b450a44051504140ba50a85497a0b4b0a2a082b052405140ba95b754b782a5ba75b07575a250a2)) = box30499_0_gram3_run0 := by decide +kernel

private theorem box30499_0_gram3_run : box30499_0_gram2_left.bind (run row30499Orientation.signs 25 0x54a0541040ba50a8b075a0b450a44051504140ba50a85497a0b4b0a2a082b052405140ba95b754b782a5ba75b07575a250a2) = box30499_0_gram3_run0 :=
  box30499_0_gram3_run0_eq

def box30499_0_gram3 : Tree 12 := .close 25 0x54a0541040ba50a8b075a0b450a44051504140ba50a85497a0b4b0a2a082b052405140ba95b754b782a5ba75b07575a250a2
private theorem box30499_0_gram3_checked : box30499_0_gram3.checkToFrom row30499Orientation.signs (fun _ => false) box30499_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box30499_0_gram3_run (by decide +kernel)

private def box30499_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30499_0_gram2_right.bind (run row30499Orientation.signs 18 0xa052a042425140515041541042ba21ba40ba50a8a1b5b2a5b065a0b465a2b0a250a2ba52))).map Grid.toRows)
private def box30499_0_gram4_run0 : Option (Grid 12) := box30499_0_gram4_run0Rows.map Grid.ofRows
private theorem box30499_0_gram4_run0_eq : (box30499_0_gram2_right.bind (run row30499Orientation.signs 18 0xa052a042425140515041541042ba21ba40ba50a8a1b5b2a5b065a0b465a2b0a250a2ba52)) = box30499_0_gram4_run0 := by decide +kernel

private theorem box30499_0_gram4_run : box30499_0_gram2_right.bind (run row30499Orientation.signs 18 0xa052a042425140515041541042ba21ba40ba50a8a1b5b2a5b065a0b465a2b0a250a2ba52) = box30499_0_gram4_run0 :=
  box30499_0_gram4_run0_eq

def box30499_0_gram4 : Tree 12 := .close 18 0xa052a042425140515041541042ba21ba40ba50a8a1b5b2a5b065a0b465a2b0a250a2ba52
private theorem box30499_0_gram4_checked : box30499_0_gram4.checkToFrom row30499Orientation.signs (fun _ => false) box30499_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30499_0_gram4_run (by decide +kernel)

def box30499_0_gram2 : Tree 12 := .split 6 0xb052405150a8b26565a250a2 5 10 (118385746852374) box30499_0_gram3 box30499_0_gram4
private theorem box30499_0_gram2_checked : box30499_0_gram2.checkToFrom row30499Orientation.signs (fun _ => false) box30499_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30499_0_gram2_run box30499_0_gram2_left_eq box30499_0_gram2_right_eq box30499_0_gram3_checked box30499_0_gram4_checked

def box30499_0_gram0 : Tree 12 := .split 12 0x70a2a072a5b795b765b754b742a7b49770a68063a082a062 5 10 (83460457259553) box30499_0_gram1 box30499_0_gram2
private theorem box30499_0_gram0_checked : box30499_0_gram0.checkToFrom row30499Orientation.signs (fun _ => false) box30499_0_start = true :=
  Tree.checkToFrom_split_eq box30499_0_gram0_run box30499_0_gram0_left_eq box30499_0_gram0_right_eq box30499_0_gram1_checked box30499_0_gram2_checked

def box30499_0 : CoherenceTree 12 := .box box30499_0_gram0

theorem box30499_0_checked : box30499_0.withAngles row30499Pattern row30499Orientation.signs row30499Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30499Pattern) (s := row30499Orientation.signs) (cuts := row30499Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box30499_0_gram0)
    box30499_0_start_eq box30499_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
