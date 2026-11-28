module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part73.Row20212Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20212 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20212_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20212Pattern row20212Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box20212_2_start : Option (Grid 12) := box20212_2_startRows.map Grid.ofRows
private theorem box20212_2_start_eq : (some (angleStart row20212Pattern row20212Cuts (204896190859312, 205265626766245))) = box20212_2_start := by decide +kernel

private def box20212_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_start.bind (run row20212Orientation.signs 10 0x925332404253432121303210ba71214021303210))).map Grid.toRows)
private def box20212_2_gram0_run0 : Option (Grid 12) := box20212_2_gram0_run0Rows.map Grid.ofRows
private theorem box20212_2_gram0_run0_eq : (box20212_2_start.bind (run row20212Orientation.signs 10 0x925332404253432121303210ba71214021303210)) = box20212_2_gram0_run0 := by decide +kernel

private theorem box20212_2_gram0_run : box20212_2_start.bind (run row20212Orientation.signs 10 0x925332404253432121303210ba71214021303210) = box20212_2_gram0_run0 :=
  box20212_2_gram0_run0_eq

private def box20212_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_2_gram0_run0 0 0 5 6 (76820929954577) false).map Grid.toRows)
private def box20212_2_gram0_left : Option (Grid 12) := box20212_2_gram0_leftRows.map Grid.ofRows
private theorem box20212_2_gram0_left_eq : splitChild? row20212Orientation.signs box20212_2_gram0_run0 0 0 5 6 (76820929954577) false = box20212_2_gram0_left := by decide +kernel

private def box20212_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_2_gram0_run0 0 0 5 6 (76820929954577) true).map Grid.toRows)
private def box20212_2_gram0_right : Option (Grid 12) := box20212_2_gram0_rightRows.map Grid.ofRows
private theorem box20212_2_gram0_right_eq : splitChild? row20212Orientation.signs box20212_2_gram0_run0 0 0 5 6 (76820929954577) true = box20212_2_gram0_right := by decide +kernel

private def box20212_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_gram0_left.bind (run row20212Orientation.signs 32 0xa942a2b1924163209143605293424321502132402130845342534051b42143215021324021402130405143215021324021402130b25140514321502132402140213042533240926542534051432150212130))).map Grid.toRows)
private def box20212_2_gram1_run0 : Option (Grid 12) := box20212_2_gram1_run0Rows.map Grid.ofRows
private theorem box20212_2_gram1_run0_eq : (box20212_2_gram0_left.bind (run row20212Orientation.signs 32 0xa942a2b1924163209143605293424321502132402130845342534051b42143215021324021402130405143215021324021402130b25140514321502132402140213042533240926542534051432150212130)) = box20212_2_gram1_run0 := by decide +kernel

private def box20212_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_gram1_run0.bind (run row20212Orientation.signs 9 0xa942a2b19241632091436052934243215021))).map Grid.toRows)
private def box20212_2_gram1_run32 : Option (Grid 12) := box20212_2_gram1_run32Rows.map Grid.ofRows
private theorem box20212_2_gram1_run32_eq : (box20212_2_gram1_run0.bind (run row20212Orientation.signs 9 0xa942a2b19241632091436052934243215021)) = box20212_2_gram1_run32 := by decide +kernel

private theorem box20212_2_gram1_run : box20212_2_gram0_left.bind (run row20212Orientation.signs 41 0xa942a2b1924163209143605293424321502132402130845342534051b42143215021324021402130405143215021324021402130b25140514321502132402140213042533240926542534051432150212130) = box20212_2_gram1_run32 :=
  run_from_eq row20212Orientation.signs 32 9 0xa942a2b1924163209143605293424321502132402130845342534051b42143215021324021402130405143215021324021402130b25140514321502132402140213042533240926542534051432150212130 box20212_2_gram1_run0_eq (box20212_2_gram1_run32_eq)

private def box20212_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_2_gram1_run32 0 0 5 6 (46824597555609) false).map Grid.toRows)
private def box20212_2_gram1_left : Option (Grid 12) := box20212_2_gram1_leftRows.map Grid.ofRows
private theorem box20212_2_gram1_left_eq : splitChild? row20212Orientation.signs box20212_2_gram1_run32 0 0 5 6 (46824597555609) false = box20212_2_gram1_left := by decide +kernel

private def box20212_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20212Orientation.signs box20212_2_gram1_run32 0 0 5 6 (46824597555609) true).map Grid.toRows)
private def box20212_2_gram1_right : Option (Grid 12) := box20212_2_gram1_rightRows.map Grid.ofRows
private theorem box20212_2_gram1_right_eq : splitChild? row20212Orientation.signs box20212_2_gram1_run32 0 0 5 6 (46824597555609) true = box20212_2_gram1_right := by decide +kernel

private def box20212_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_gram1_left.bind (run row20212Orientation.signs 32 0xb3a7b352a342a2b1b2a1ba61a261b69561946432b98063958043b0529042b2a1b94193419241849063a7a296a942a34291429042a2b1b2a19241a29691439043a9429342924191a69265619464526152))).map Grid.toRows)
private def box20212_2_gram2_run0 : Option (Grid 12) := box20212_2_gram2_run0Rows.map Grid.ofRows
private theorem box20212_2_gram2_run0_eq : (box20212_2_gram1_left.bind (run row20212Orientation.signs 32 0xb3a7b352a342a2b1b2a1ba61a261b69561946432b98063958043b0529042b2a1b94193419241849063a7a296a942a34291429042a2b1b2a19241a29691439043a9429342924191a69265619464526152)) = box20212_2_gram2_run0 := by decide +kernel

private def box20212_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_gram2_run0.bind (run row20212Orientation.signs 8 0xb3a7b352a342a2b1b2a1ba61a261b695))).map Grid.toRows)
private def box20212_2_gram2_run32 : Option (Grid 12) := box20212_2_gram2_run32Rows.map Grid.ofRows
private theorem box20212_2_gram2_run32_eq : (box20212_2_gram2_run0.bind (run row20212Orientation.signs 8 0xb3a7b352a342a2b1b2a1ba61a261b695)) = box20212_2_gram2_run32 := by decide +kernel

private theorem box20212_2_gram2_run : box20212_2_gram1_left.bind (run row20212Orientation.signs 40 0xb3a7b352a342a2b1b2a1ba61a261b69561946432b98063958043b0529042b2a1b94193419241849063a7a296a942a34291429042a2b1b2a19241a29691439043a9429342924191a69265619464526152) = box20212_2_gram2_run32 :=
  run_from_eq row20212Orientation.signs 32 8 0xb3a7b352a342a2b1b2a1ba61a261b69561946432b98063958043b0529042b2a1b94193419241849063a7a296a942a34291429042a2b1b2a19241a29691439043a9429342924191a69265619464526152 box20212_2_gram2_run0_eq (box20212_2_gram2_run32_eq)

def box20212_2_gram2 : Tree 12 := .close 40 0xb3a7b352a342a2b1b2a1ba61a261b69561946432b98063958043b0529042b2a1b94193419241849063a7a296a942a34291429042a2b1b2a19241a29691439043a9429342924191a69265619464526152
private theorem box20212_2_gram2_checked : box20212_2_gram2.checkToFrom row20212Orientation.signs (fun _ => false) box20212_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box20212_2_gram2_run (by decide +kernel)

private def box20212_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_gram1_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_2_gram3_run0 : Option (Grid 12) := box20212_2_gram3_run0Rows.map Grid.ofRows
private theorem box20212_2_gram3_run0_eq : (box20212_2_gram1_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_2_gram3_run0 := by decide +kernel

private theorem box20212_2_gram3_run : box20212_2_gram1_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_2_gram3_run0 :=
  box20212_2_gram3_run0_eq

def box20212_2_gram3 : Tree 12 := .close 1 0x9562
private theorem box20212_2_gram3_checked : box20212_2_gram3.checkToFrom row20212Orientation.signs (fun _ => false) box20212_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box20212_2_gram3_run (by decide +kernel)

def box20212_2_gram1 : Tree 12 := .split 41 0xa942a2b1924163209143605293424321502132402130845342534051b42143215021324021402130405143215021324021402130b25140514321502132402140213042533240926542534051432150212130 5 6 (46824597555609) box20212_2_gram2 box20212_2_gram3
private theorem box20212_2_gram1_checked : box20212_2_gram1.checkToFrom row20212Orientation.signs (fun _ => false) box20212_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box20212_2_gram1_run box20212_2_gram1_left_eq box20212_2_gram1_right_eq box20212_2_gram2_checked box20212_2_gram3_checked

private def box20212_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20212_2_gram0_right.bind (run row20212Orientation.signs 1 0x9562))).map Grid.toRows)
private def box20212_2_gram4_run0 : Option (Grid 12) := box20212_2_gram4_run0Rows.map Grid.ofRows
private theorem box20212_2_gram4_run0_eq : (box20212_2_gram0_right.bind (run row20212Orientation.signs 1 0x9562)) = box20212_2_gram4_run0 := by decide +kernel

private theorem box20212_2_gram4_run : box20212_2_gram0_right.bind (run row20212Orientation.signs 1 0x9562) = box20212_2_gram4_run0 :=
  box20212_2_gram4_run0_eq

def box20212_2_gram4 : Tree 12 := .close 1 0x9562
private theorem box20212_2_gram4_checked : box20212_2_gram4.checkToFrom row20212Orientation.signs (fun _ => false) box20212_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box20212_2_gram4_run (by decide +kernel)

def box20212_2_gram0 : Tree 12 := .split 10 0x925332404253432121303210ba71214021303210 5 6 (76820929954577) box20212_2_gram1 box20212_2_gram4
private theorem box20212_2_gram0_checked : box20212_2_gram0.checkToFrom row20212Orientation.signs (fun _ => false) box20212_2_start = true :=
  Tree.checkToFrom_split_eq box20212_2_gram0_run box20212_2_gram0_left_eq box20212_2_gram0_right_eq box20212_2_gram1_checked box20212_2_gram4_checked

def box20212_2 : CoherenceTree 12 := .box box20212_2_gram0

theorem box20212_2_checked : box20212_2.withAngles row20212Pattern row20212Orientation.signs row20212Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20212Pattern) (s := row20212Orientation.signs) (cuts := row20212Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box20212_2_gram0)
    box20212_2_start_eq box20212_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
