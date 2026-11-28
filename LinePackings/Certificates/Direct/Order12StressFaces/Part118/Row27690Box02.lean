module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27690 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27690_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27690Pattern row27690Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box27690_2_start : Option (Grid 12) := box27690_2_startRows.map Grid.ofRows
private theorem box27690_2_start_eq : (some (angleStart row27690Pattern row27690Cuts (206743370393976, 207482242207841))) = box27690_2_start := by decide +kernel

private def box27690_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_2_start.bind (run row27690Orientation.signs 14 0xb49776b2a6b7b276638597b476b2635173a996b7b397618580545481))).map Grid.toRows)
private def box27690_2_gram0_run0 : Option (Grid 12) := box27690_2_gram0_run0Rows.map Grid.ofRows
private theorem box27690_2_gram0_run0_eq : (box27690_2_start.bind (run row27690Orientation.signs 14 0xb49776b2a6b7b276638597b476b2635173a996b7b397618580545481)) = box27690_2_gram0_run0 := by decide +kernel

private theorem box27690_2_gram0_run : box27690_2_start.bind (run row27690Orientation.signs 14 0xb49776b2a6b7b276638597b476b2635173a996b7b397618580545481) = box27690_2_gram0_run0 :=
  box27690_2_gram0_run0_eq

private def box27690_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_2_gram0_run0 0 0 3 11 (-129689431163857) false).map Grid.toRows)
private def box27690_2_gram0_left : Option (Grid 12) := box27690_2_gram0_leftRows.map Grid.ofRows
private theorem box27690_2_gram0_left_eq : splitChild? row27690Orientation.signs box27690_2_gram0_run0 0 0 3 11 (-129689431163857) false = box27690_2_gram0_left := by decide +kernel

private def box27690_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_2_gram0_run0 0 0 3 11 (-129689431163857) true).map Grid.toRows)
private def box27690_2_gram0_right : Option (Grid 12) := box27690_2_gram0_rightRows.map Grid.ofRows
private theorem box27690_2_gram0_right_eq : splitChild? row27690Orientation.signs box27690_2_gram0_run0 0 0 3 11 (-129689431163857) true = box27690_2_gram0_right := by decide +kernel

private def box27690_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_2_gram0_left.bind (run row27690Orientation.signs 15 0x63b996a3a65363b996a3a65363b996a363b996a363b996a363b9a3b873b8))).map Grid.toRows)
private def box27690_2_gram1_run0 : Option (Grid 12) := box27690_2_gram1_run0Rows.map Grid.ofRows
private theorem box27690_2_gram1_run0_eq : (box27690_2_gram0_left.bind (run row27690Orientation.signs 15 0x63b996a3a65363b996a3a65363b996a363b996a363b996a363b9a3b873b8)) = box27690_2_gram1_run0 := by decide +kernel

private theorem box27690_2_gram1_run : box27690_2_gram0_left.bind (run row27690Orientation.signs 15 0x63b996a3a65363b996a3a65363b996a363b996a363b996a363b9a3b873b8) = box27690_2_gram1_run0 :=
  box27690_2_gram1_run0_eq

private def box27690_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_2_gram1_run0 0 0 3 11 (-168585836685849) false).map Grid.toRows)
private def box27690_2_gram1_left : Option (Grid 12) := box27690_2_gram1_leftRows.map Grid.ofRows
private theorem box27690_2_gram1_left_eq : splitChild? row27690Orientation.signs box27690_2_gram1_run0 0 0 3 11 (-168585836685849) false = box27690_2_gram1_left := by decide +kernel

private def box27690_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_2_gram1_run0 0 0 3 11 (-168585836685849) true).map Grid.toRows)
private def box27690_2_gram1_right : Option (Grid 12) := box27690_2_gram1_rightRows.map Grid.ofRows
private theorem box27690_2_gram1_right_eq : splitChild? row27690Orientation.signs box27690_2_gram1_run0 0 0 3 11 (-168585836685849) true = box27690_2_gram1_right := by decide +kernel

private def box27690_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_2_gram1_left.bind (run row27690Orientation.signs 26 0xb74343b973b8b39797b4b49343a7b397a3b873b8a4b7b39797b4a4535431b49043b997a3b083b0738073b490a3b873b8b083b073))).map Grid.toRows)
private def box27690_2_gram2_run0 : Option (Grid 12) := box27690_2_gram2_run0Rows.map Grid.ofRows
private theorem box27690_2_gram2_run0_eq : (box27690_2_gram1_left.bind (run row27690Orientation.signs 26 0xb74343b973b8b39797b4b49343a7b397a3b873b8a4b7b39797b4a4535431b49043b997a3b083b0738073b490a3b873b8b083b073)) = box27690_2_gram2_run0 := by decide +kernel

private theorem box27690_2_gram2_run : box27690_2_gram1_left.bind (run row27690Orientation.signs 26 0xb74343b973b8b39797b4b49343a7b397a3b873b8a4b7b39797b4a4535431b49043b997a3b083b0738073b490a3b873b8b083b073) = box27690_2_gram2_run0 :=
  box27690_2_gram2_run0_eq

def box27690_2_gram2 : Tree 12 := .close 26 0xb74343b973b8b39797b4b49343a7b397a3b873b8a4b7b39797b4a4535431b49043b997a3b083b0738073b490a3b873b8b083b073
private theorem box27690_2_gram2_checked : box27690_2_gram2.checkToFrom row27690Orientation.signs (fun _ => false) box27690_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27690_2_gram2_run (by decide +kernel)

private def box27690_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_2_gram1_right.bind (run row27690Orientation.signs 32 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185b07576a375a3a673b573b073507385638163a653865376b270626031213063b932b75386b2766385618596a376a375a3a673a653865363b9a3b873b896a3a653))).map Grid.toRows)
private def box27690_2_gram3_run0 : Option (Grid 12) := box27690_2_gram3_run0Rows.map Grid.ofRows
private theorem box27690_2_gram3_run0_eq : (box27690_2_gram1_right.bind (run row27690Orientation.signs 32 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185b07576a375a3a673b573b073507385638163a653865376b270626031213063b932b75386b2766385618596a376a375a3a673a653865363b9a3b873b896a3a653)) = box27690_2_gram3_run0 := by decide +kernel

private def box27690_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_2_gram3_run0.bind (run row27690Orientation.signs 23 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185))).map Grid.toRows)
private def box27690_2_gram3_run32 : Option (Grid 12) := box27690_2_gram3_run32Rows.map Grid.ofRows
private theorem box27690_2_gram3_run32_eq : (box27690_2_gram3_run0.bind (run row27690Orientation.signs 23 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185)) = box27690_2_gram3_run32 := by decide +kernel

private theorem box27690_2_gram3_run : box27690_2_gram1_right.bind (run row27690Orientation.signs 55 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185b07576a375a3a673b573b073507385638163a653865376b270626031213063b932b75386b2766385618596a376a375a3a673a653865363b9a3b873b896a3a653) = box27690_2_gram3_run32 :=
  run_from_eq row27690Orientation.signs 32 23 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185b07576a375a3a673b573b073507385638163a653865376b270626031213063b932b75386b2766385618596a376a375a3a673a653865363b9a3b873b896a3a653 box27690_2_gram3_run0_eq (box27690_2_gram3_run32_eq)

def box27690_2_gram3 : Tree 12 := .close 55 0x321032b721b7b1877386b376b27663a5b174715376b27162b4902130321086ba76baa6b732b75386b27663856185b07576a375a3a673b573b073507385638163a653865376b270626031213063b932b75386b2766385618596a376a375a3a673a653865363b9a3b873b896a3a653
private theorem box27690_2_gram3_checked : box27690_2_gram3.checkToFrom row27690Orientation.signs (fun _ => false) box27690_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27690_2_gram3_run (by decide +kernel)

def box27690_2_gram1 : Tree 12 := .split 15 0x63b996a3a65363b996a3a65363b996a363b996a363b996a363b9a3b873b8 3 11 (-168585836685849) box27690_2_gram2 box27690_2_gram3
private theorem box27690_2_gram1_checked : box27690_2_gram1.checkToFrom row27690Orientation.signs (fun _ => false) box27690_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27690_2_gram1_run box27690_2_gram1_left_eq box27690_2_gram1_right_eq box27690_2_gram2_checked box27690_2_gram3_checked

private def box27690_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_2_gram0_right.bind (run row27690Orientation.signs 14 0x73b67385b375758375ba63a975b873b876a8b5a6a6b3a65373b963b9))).map Grid.toRows)
private def box27690_2_gram4_run0 : Option (Grid 12) := box27690_2_gram4_run0Rows.map Grid.ofRows
private theorem box27690_2_gram4_run0_eq : (box27690_2_gram0_right.bind (run row27690Orientation.signs 14 0x73b67385b375758375ba63a975b873b876a8b5a6a6b3a65373b963b9)) = box27690_2_gram4_run0 := by decide +kernel

private theorem box27690_2_gram4_run : box27690_2_gram0_right.bind (run row27690Orientation.signs 14 0x73b67385b375758375ba63a975b873b876a8b5a6a6b3a65373b963b9) = box27690_2_gram4_run0 :=
  box27690_2_gram4_run0_eq

def box27690_2_gram4 : Tree 12 := .close 14 0x73b67385b375758375ba63a975b873b876a8b5a6a6b3a65373b963b9
private theorem box27690_2_gram4_checked : box27690_2_gram4.checkToFrom row27690Orientation.signs (fun _ => false) box27690_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box27690_2_gram4_run (by decide +kernel)

def box27690_2_gram0 : Tree 12 := .split 14 0xb49776b2a6b7b276638597b476b2635173a996b7b397618580545481 3 11 (-129689431163857) box27690_2_gram1 box27690_2_gram4
private theorem box27690_2_gram0_checked : box27690_2_gram0.checkToFrom row27690Orientation.signs (fun _ => false) box27690_2_start = true :=
  Tree.checkToFrom_split_eq box27690_2_gram0_run box27690_2_gram0_left_eq box27690_2_gram0_right_eq box27690_2_gram1_checked box27690_2_gram4_checked

def box27690_2 : CoherenceTree 12 := .box box27690_2_gram0

theorem box27690_2_checked : box27690_2.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27690Pattern) (s := row27690Orientation.signs) (cuts := row27690Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box27690_2_gram0)
    box27690_2_start_eq box27690_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
