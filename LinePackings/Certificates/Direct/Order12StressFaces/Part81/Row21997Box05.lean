module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21997 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21997_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21997Pattern row21997Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box21997_5_start : Option (Grid 12) := box21997_5_startRows.map Grid.ofRows
private theorem box21997_5_start_eq : (some (angleStart row21997Pattern row21997Cuts (207112806300908, 207482242207841))) = box21997_5_start := by decide +kernel

private def box21997_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_start.bind (run row21997Orientation.signs 22 0x21303210b25321533210215321303210718521537152805150212130321095b385b3b0939583215321303210))).map Grid.toRows)
private def box21997_5_gram0_run0 : Option (Grid 12) := box21997_5_gram0_run0Rows.map Grid.ofRows
private theorem box21997_5_gram0_run0_eq : (box21997_5_start.bind (run row21997Orientation.signs 22 0x21303210b25321533210215321303210718521537152805150212130321095b385b3b0939583215321303210)) = box21997_5_gram0_run0 := by decide +kernel

private theorem box21997_5_gram0_run : box21997_5_start.bind (run row21997Orientation.signs 22 0x21303210b25321533210215321303210718521537152805150212130321095b385b3b0939583215321303210) = box21997_5_gram0_run0 :=
  box21997_5_gram0_run0_eq

private def box21997_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_5_gram0_run0 0 0 1 11 (118350266887546) false).map Grid.toRows)
private def box21997_5_gram0_left : Option (Grid 12) := box21997_5_gram0_leftRows.map Grid.ofRows
private theorem box21997_5_gram0_left_eq : splitChild? row21997Orientation.signs box21997_5_gram0_run0 0 0 1 11 (118350266887546) false = box21997_5_gram0_left := by decide +kernel

private def box21997_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_5_gram0_run0 0 0 1 11 (118350266887546) true).map Grid.toRows)
private def box21997_5_gram0_right : Option (Grid 12) := box21997_5_gram0_rightRows.map Grid.ofRows
private theorem box21997_5_gram0_right_eq : splitChild? row21997Orientation.signs box21997_5_gram0_run0 0 0 1 11 (118350266887546) true = box21997_5_gram0_right := by decide +kernel

private def box21997_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram0_left.bind (run row21997Orientation.signs 10 0xb53232b1b2312130321021b5b253b13221303210))).map Grid.toRows)
private def box21997_5_gram1_run0 : Option (Grid 12) := box21997_5_gram1_run0Rows.map Grid.ofRows
private theorem box21997_5_gram1_run0_eq : (box21997_5_gram0_left.bind (run row21997Orientation.signs 10 0xb53232b1b2312130321021b5b253b13221303210)) = box21997_5_gram1_run0 := by decide +kernel

private theorem box21997_5_gram1_run : box21997_5_gram0_left.bind (run row21997Orientation.signs 10 0xb53232b1b2312130321021b5b253b13221303210) = box21997_5_gram1_run0 :=
  box21997_5_gram1_run0_eq

def box21997_5_gram1 : Tree 12 := .close 10 0xb53232b1b2312130321021b5b253b13221303210
private theorem box21997_5_gram1_checked : box21997_5_gram1.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box21997_5_gram1_run (by decide +kernel)

private def box21997_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram0_right.bind (run row21997Orientation.signs 5 0x5021a197719091b57032))).map Grid.toRows)
private def box21997_5_gram2_run0 : Option (Grid 12) := box21997_5_gram2_run0Rows.map Grid.ofRows
private theorem box21997_5_gram2_run0_eq : (box21997_5_gram0_right.bind (run row21997Orientation.signs 5 0x5021a197719091b57032)) = box21997_5_gram2_run0 := by decide +kernel

private theorem box21997_5_gram2_run : box21997_5_gram0_right.bind (run row21997Orientation.signs 5 0x5021a197719091b57032) = box21997_5_gram2_run0 :=
  box21997_5_gram2_run0_eq

private def box21997_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_5_gram2_run0 0 0 1 11 (142308213184204) false).map Grid.toRows)
private def box21997_5_gram2_left : Option (Grid 12) := box21997_5_gram2_leftRows.map Grid.ofRows
private theorem box21997_5_gram2_left_eq : splitChild? row21997Orientation.signs box21997_5_gram2_run0 0 0 1 11 (142308213184204) false = box21997_5_gram2_left := by decide +kernel

private def box21997_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_5_gram2_run0 0 0 1 11 (142308213184204) true).map Grid.toRows)
private def box21997_5_gram2_right : Option (Grid 12) := box21997_5_gram2_rightRows.map Grid.ofRows
private theorem box21997_5_gram2_right_eq : splitChild? row21997Orientation.signs box21997_5_gram2_run0 0 0 1 11 (142308213184204) true = box21997_5_gram2_right := by decide +kernel

private def box21997_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram2_left.bind (run row21997Orientation.signs 15 0x2130a09721b5b253321021b59083b2537091b6902130321021b580b3b051))).map Grid.toRows)
private def box21997_5_gram3_run0 : Option (Grid 12) := box21997_5_gram3_run0Rows.map Grid.ofRows
private theorem box21997_5_gram3_run0_eq : (box21997_5_gram2_left.bind (run row21997Orientation.signs 15 0x2130a09721b5b253321021b59083b2537091b6902130321021b580b3b051)) = box21997_5_gram3_run0 := by decide +kernel

private theorem box21997_5_gram3_run : box21997_5_gram2_left.bind (run row21997Orientation.signs 15 0x2130a09721b5b253321021b59083b2537091b6902130321021b580b3b051) = box21997_5_gram3_run0 :=
  box21997_5_gram3_run0_eq

private def box21997_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_5_gram3_run0 0 0 1 11 (130329240035875) false).map Grid.toRows)
private def box21997_5_gram3_left : Option (Grid 12) := box21997_5_gram3_leftRows.map Grid.ofRows
private theorem box21997_5_gram3_left_eq : splitChild? row21997Orientation.signs box21997_5_gram3_run0 0 0 1 11 (130329240035875) false = box21997_5_gram3_left := by decide +kernel

private def box21997_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21997Orientation.signs box21997_5_gram3_run0 0 0 1 11 (130329240035875) true).map Grid.toRows)
private def box21997_5_gram3_right : Option (Grid 12) := box21997_5_gram3_rightRows.map Grid.ofRows
private theorem box21997_5_gram3_right_eq : splitChild? row21997Orientation.signs box21997_5_gram3_run0 0 0 1 11 (130329240035875) true = box21997_5_gram3_right := by decide +kernel

private def box21997_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram3_left.bind (run row21997Orientation.signs 32 0xb094b06460b2403194b043b0b6a0b4a0b690b4909460a640a06460b24031a6b094b043b0b4a0b690a09790b3b25360b2a0917091b031b690321071a991b521b595b3b25353b1b0513210))).map Grid.toRows)
private def box21997_5_gram4_run0 : Option (Grid 12) := box21997_5_gram4_run0Rows.map Grid.ofRows
private theorem box21997_5_gram4_run0_eq : (box21997_5_gram3_left.bind (run row21997Orientation.signs 32 0xb094b06460b2403194b043b0b6a0b4a0b690b4909460a640a06460b24031a6b094b043b0b4a0b690a09790b3b25360b2a0917091b031b690321071a991b521b595b3b25353b1b0513210)) = box21997_5_gram4_run0 := by decide +kernel

private def box21997_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram4_run0.bind (run row21997Orientation.signs 5 0xb094b06460b2403194b0))).map Grid.toRows)
private def box21997_5_gram4_run32 : Option (Grid 12) := box21997_5_gram4_run32Rows.map Grid.ofRows
private theorem box21997_5_gram4_run32_eq : (box21997_5_gram4_run0.bind (run row21997Orientation.signs 5 0xb094b06460b2403194b0)) = box21997_5_gram4_run32 := by decide +kernel

private theorem box21997_5_gram4_run : box21997_5_gram3_left.bind (run row21997Orientation.signs 37 0xb094b06460b2403194b043b0b6a0b4a0b690b4909460a640a06460b24031a6b094b043b0b4a0b690a09790b3b25360b2a0917091b031b690321071a991b521b595b3b25353b1b0513210) = box21997_5_gram4_run32 :=
  run_from_eq row21997Orientation.signs 32 5 0xb094b06460b2403194b043b0b6a0b4a0b690b4909460a640a06460b24031a6b094b043b0b4a0b690a09790b3b25360b2a0917091b031b690321071a991b521b595b3b25353b1b0513210 box21997_5_gram4_run0_eq (box21997_5_gram4_run32_eq)

def box21997_5_gram4 : Tree 12 := .close 37 0xb094b06460b2403194b043b0b6a0b4a0b690b4909460a640a06460b24031a6b094b043b0b4a0b690a09790b3b25360b2a0917091b031b690321071a991b521b595b3b25353b1b0513210
private theorem box21997_5_gram4_checked : box21997_5_gram4.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box21997_5_gram4_run (by decide +kernel)

private def box21997_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram3_right.bind (run row21997Orientation.signs 32 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164a064b25360b270914091a6b094b032b0b4a0b69061909460a640a097908360b2a0917091b69071a991b595b385b381b390b380b3b25360b253b1b051b0313210))).map Grid.toRows)
private def box21997_5_gram5_run0 : Option (Grid 12) := box21997_5_gram5_run0Rows.map Grid.ofRows
private theorem box21997_5_gram5_run0_eq : (box21997_5_gram3_right.bind (run row21997Orientation.signs 32 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164a064b25360b270914091a6b094b032b0b4a0b69061909460a640a097908360b2a0917091b69071a991b595b385b381b390b380b3b25360b253b1b051b0313210)) = box21997_5_gram5_run0 := by decide +kernel

private def box21997_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram5_run0.bind (run row21997Orientation.signs 24 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164))).map Grid.toRows)
private def box21997_5_gram5_run32 : Option (Grid 12) := box21997_5_gram5_run32Rows.map Grid.ofRows
private theorem box21997_5_gram5_run32_eq : (box21997_5_gram5_run0.bind (run row21997Orientation.signs 24 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164)) = box21997_5_gram5_run32 := by decide +kernel

private theorem box21997_5_gram5_run : box21997_5_gram3_right.bind (run row21997Orientation.signs 56 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164a064b25360b270914091a6b094b032b0b4a0b69061909460a640a097908360b2a0917091b69071a991b595b385b381b390b380b3b25360b253b1b051b0313210) = box21997_5_gram5_run32 :=
  run_from_eq row21997Orientation.signs 32 24 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164a064b25360b270914091a6b094b032b0b4a0b69061909460a640a097908360b2a0917091b69071a991b595b385b381b390b380b3b25360b253b1b051b0313210 box21997_5_gram5_run0_eq (box21997_5_gram5_run32_eq)

def box21997_5_gram5 : Tree 12 := .close 56 0xb762765275b1b7a1b7917691978165818571a19071906190a960b640a64071a961a970a940a9a097a1946194a094a164a064b25360b270914091a6b094b032b0b4a0b69061909460a640a097908360b2a0917091b69071a991b595b385b381b390b380b3b25360b253b1b051b0313210
private theorem box21997_5_gram5_checked : box21997_5_gram5.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box21997_5_gram5_run (by decide +kernel)

def box21997_5_gram3 : Tree 12 := .split 15 0x2130a09721b5b253321021b59083b2537091b6902130321021b580b3b051 1 11 (130329240035875) box21997_5_gram4 box21997_5_gram5
private theorem box21997_5_gram3_checked : box21997_5_gram3.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box21997_5_gram3_run box21997_5_gram3_left_eq box21997_5_gram3_right_eq box21997_5_gram4_checked box21997_5_gram5_checked

private def box21997_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21997_5_gram2_right.bind (run row21997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box21997_5_gram6_run0 : Option (Grid 12) := box21997_5_gram6_run0Rows.map Grid.ofRows
private theorem box21997_5_gram6_run0_eq : (box21997_5_gram2_right.bind (run row21997Orientation.signs 1 0xb031)) = box21997_5_gram6_run0 := by decide +kernel

private theorem box21997_5_gram6_run : box21997_5_gram2_right.bind (run row21997Orientation.signs 1 0xb031) = box21997_5_gram6_run0 :=
  box21997_5_gram6_run0_eq

def box21997_5_gram6 : Tree 12 := .close 1 0xb031
private theorem box21997_5_gram6_checked : box21997_5_gram6.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box21997_5_gram6_run (by decide +kernel)

def box21997_5_gram2 : Tree 12 := .split 5 0x5021a197719091b57032 1 11 (142308213184204) box21997_5_gram3 box21997_5_gram6
private theorem box21997_5_gram2_checked : box21997_5_gram2.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box21997_5_gram2_run box21997_5_gram2_left_eq box21997_5_gram2_right_eq box21997_5_gram3_checked box21997_5_gram6_checked

def box21997_5_gram0 : Tree 12 := .split 22 0x21303210b25321533210215321303210718521537152805150212130321095b385b3b0939583215321303210 1 11 (118350266887546) box21997_5_gram1 box21997_5_gram2
private theorem box21997_5_gram0_checked : box21997_5_gram0.checkToFrom row21997Orientation.signs (fun _ => false) box21997_5_start = true :=
  Tree.checkToFrom_split_eq box21997_5_gram0_run box21997_5_gram0_left_eq box21997_5_gram0_right_eq box21997_5_gram1_checked box21997_5_gram2_checked

def box21997_5 : CoherenceTree 12 := .box box21997_5_gram0

theorem box21997_5_checked : box21997_5.withAngles row21997Pattern row21997Orientation.signs row21997Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21997Pattern) (s := row21997Orientation.signs) (cuts := row21997Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box21997_5_gram0)
    box21997_5_start_eq box21997_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
