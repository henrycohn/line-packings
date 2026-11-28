module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21981Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21981 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21981_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21981Pattern row21981Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21981_3_start : Option (Grid 12) := box21981_3_startRows.map Grid.ofRows
private theorem box21981_3_start_eq : (some (angleStart row21981Pattern row21981Cuts (206743370393976, 207112806300908))) = box21981_3_start := by decide +kernel

private def box21981_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_start.bind (run row21981Orientation.signs 15 0x215321303210706421532130321021533210709421537490946021303210))).map Grid.toRows)
private def box21981_3_gram0_run0 : Option (Grid 12) := box21981_3_gram0_run0Rows.map Grid.ofRows
private theorem box21981_3_gram0_run0_eq : (box21981_3_start.bind (run row21981Orientation.signs 15 0x215321303210706421532130321021533210709421537490946021303210)) = box21981_3_gram0_run0 := by decide +kernel

private theorem box21981_3_gram0_run : box21981_3_start.bind (run row21981Orientation.signs 15 0x215321303210706421532130321021533210709421537490946021303210) = box21981_3_gram0_run0 :=
  box21981_3_gram0_run0_eq

private def box21981_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_3_gram0_run0 0 0 0 7 (143338101032177) false).map Grid.toRows)
private def box21981_3_gram0_left : Option (Grid 12) := box21981_3_gram0_leftRows.map Grid.ofRows
private theorem box21981_3_gram0_left_eq : splitChild? row21981Orientation.signs box21981_3_gram0_run0 0 0 0 7 (143338101032177) false = box21981_3_gram0_left := by decide +kernel

private def box21981_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_3_gram0_run0 0 0 0 7 (143338101032177) true).map Grid.toRows)
private def box21981_3_gram0_right : Option (Grid 12) := box21981_3_gram0_rightRows.map Grid.ofRows
private theorem box21981_3_gram0_right_eq : splitChild? row21981Orientation.signs box21981_3_gram0_run0 0 0 0 7 (143338101032177) true = box21981_3_gram0_right := by decide +kernel

private def box21981_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_gram0_left.bind (run row21981Orientation.signs 21 0x54a354314310407660724321213032107064215343a26072213032104276706421537460213074203210))).map Grid.toRows)
private def box21981_3_gram1_run0 : Option (Grid 12) := box21981_3_gram1_run0Rows.map Grid.ofRows
private theorem box21981_3_gram1_run0_eq : (box21981_3_gram0_left.bind (run row21981Orientation.signs 21 0x54a354314310407660724321213032107064215343a26072213032104276706421537460213074203210)) = box21981_3_gram1_run0 := by decide +kernel

private theorem box21981_3_gram1_run : box21981_3_gram0_left.bind (run row21981Orientation.signs 21 0x54a354314310407660724321213032107064215343a26072213032104276706421537460213074203210) = box21981_3_gram1_run0 :=
  box21981_3_gram1_run0_eq

def box21981_3_gram1 : Tree 12 := .close 21 0x54a354314310407660724321213032107064215343a26072213032104276706421537460213074203210
private theorem box21981_3_gram1_checked : box21981_3_gram1.checkToFrom row21981Orientation.signs (fun _ => false) box21981_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box21981_3_gram1_run (by decide +kernel)

private theorem box21981_3_gram2_run : box21981_3_gram0_right.bind (run row21981Orientation.signs 0 0x0) = box21981_3_gram0_right :=
  run_from_zero row21981Orientation.signs 0 box21981_3_gram0_right

private def box21981_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_3_gram0_right 0 0 1 2 (82735117237516) false).map Grid.toRows)
private def box21981_3_gram2_left : Option (Grid 12) := box21981_3_gram2_leftRows.map Grid.ofRows
private theorem box21981_3_gram2_left_eq : splitChild? row21981Orientation.signs box21981_3_gram0_right 0 0 1 2 (82735117237516) false = box21981_3_gram2_left := by decide +kernel

private def box21981_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21981Orientation.signs box21981_3_gram0_right 0 0 1 2 (82735117237516) true).map Grid.toRows)
private def box21981_3_gram2_right : Option (Grid 12) := box21981_3_gram2_rightRows.map Grid.ofRows
private theorem box21981_3_gram2_right_eq : splitChild? row21981Orientation.signs box21981_3_gram0_right 0 0 1 2 (82735117237516) true = box21981_3_gram2_right := by decide +kernel

private def box21981_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_gram2_left.bind (run row21981Orientation.signs 32 0xb094b493904343a2b352b052b24194b0b4909460a2b5b4a5b09454a3b2839043b352b05254324351b0514051b241532143213210b4a5b1a521a5ba8554a3a142a13254318521432150213210))).map Grid.toRows)
private def box21981_3_gram3_run0 : Option (Grid 12) := box21981_3_gram3_run0Rows.map Grid.ofRows
private theorem box21981_3_gram3_run0_eq : (box21981_3_gram2_left.bind (run row21981Orientation.signs 32 0xb094b493904343a2b352b052b24194b0b4909460a2b5b4a5b09454a3b2839043b352b05254324351b0514051b241532143213210b4a5b1a521a5ba8554a3a142a13254318521432150213210)) = box21981_3_gram3_run0 := by decide +kernel

private def box21981_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_gram3_run0.bind (run row21981Orientation.signs 6 0xb094b493904343a2b352b052))).map Grid.toRows)
private def box21981_3_gram3_run32 : Option (Grid 12) := box21981_3_gram3_run32Rows.map Grid.ofRows
private theorem box21981_3_gram3_run32_eq : (box21981_3_gram3_run0.bind (run row21981Orientation.signs 6 0xb094b493904343a2b352b052)) = box21981_3_gram3_run32 := by decide +kernel

private theorem box21981_3_gram3_run : box21981_3_gram2_left.bind (run row21981Orientation.signs 38 0xb094b493904343a2b352b052b24194b0b4909460a2b5b4a5b09454a3b2839043b352b05254324351b0514051b241532143213210b4a5b1a521a5ba8554a3a142a13254318521432150213210) = box21981_3_gram3_run32 :=
  run_from_eq row21981Orientation.signs 32 6 0xb094b493904343a2b352b052b24194b0b4909460a2b5b4a5b09454a3b2839043b352b05254324351b0514051b241532143213210b4a5b1a521a5ba8554a3a142a13254318521432150213210 box21981_3_gram3_run0_eq (box21981_3_gram3_run32_eq)

def box21981_3_gram3 : Tree 12 := .close 38 0xb094b493904343a2b352b052b24194b0b4909460a2b5b4a5b09454a3b2839043b352b05254324351b0514051b241532143213210b4a5b1a521a5ba8554a3a142a13254318521432150213210
private theorem box21981_3_gram3_checked : box21981_3_gram3.checkToFrom row21981Orientation.signs (fun _ => false) box21981_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box21981_3_gram3_run (by decide +kernel)

private def box21981_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_gram2_right.bind (run row21981Orientation.signs 32 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba215421b32153214321b021502121303210b1a5ba85b283b052a1428532a132b251b321532121303210b1a5ba85b2835432a132b2518521b3214321502121303210))).map Grid.toRows)
private def box21981_3_gram4_run0 : Option (Grid 12) := box21981_3_gram4_run0Rows.map Grid.ofRows
private theorem box21981_3_gram4_run0_eq : (box21981_3_gram2_right.bind (run row21981Orientation.signs 32 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba215421b32153214321b021502121303210b1a5ba85b283b052a1428532a132b251b321532121303210b1a5ba85b2835432a132b2518521b3214321502121303210)) = box21981_3_gram4_run0 := by decide +kernel

private def box21981_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_gram4_run0.bind (run row21981Orientation.signs 32 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba21))).map Grid.toRows)
private def box21981_3_gram4_run32 : Option (Grid 12) := box21981_3_gram4_run32Rows.map Grid.ofRows
private theorem box21981_3_gram4_run32_eq : (box21981_3_gram4_run0.bind (run row21981Orientation.signs 32 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba21)) = box21981_3_gram4_run32 := by decide +kernel

private def box21981_3_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21981_3_gram4_run32.bind (run row21981Orientation.signs 31 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a5))).map Grid.toRows)
private def box21981_3_gram4_run64 : Option (Grid 12) := box21981_3_gram4_run64Rows.map Grid.ofRows
private theorem box21981_3_gram4_run64_eq : (box21981_3_gram4_run32.bind (run row21981Orientation.signs 31 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a5)) = box21981_3_gram4_run64 := by decide +kernel

private theorem box21981_3_gram4_run : box21981_3_gram2_right.bind (run row21981Orientation.signs 95 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba215421b32153214321b021502121303210b1a5ba85b283b052a1428532a132b251b321532121303210b1a5ba85b2835432a132b2518521b3214321502121303210) = box21981_3_gram4_run64 :=
  run_from_eq row21981Orientation.signs 32 63 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba215421b32153214321b021502121303210b1a5ba85b283b052a1428532a132b251b321532121303210b1a5ba85b2835432a132b2518521b3214321502121303210 box21981_3_gram4_run0_eq (run_from_eq row21981Orientation.signs 32 31 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba21 box21981_3_gram4_run32_eq (box21981_3_gram4_run64_eq))

def box21981_3_gram4 : Tree 12 := .close 95 0xb094b064904343a2403194b0b690b4909460a3b8a2b5b4a554a3b283904343a2b052b25140315421b3214321b02194b0946021303210a3b8a2b5b4a5b1a554a3b283904343a2b352b052a142a132b2514051ba41b32153214321b02194b0b490946021303210a3b8a2b5b4a5b1a554a3b283b352b052a132b2514051ba215421b32153214321b021502121303210b1a5ba85b283b052a1428532a132b251b321532121303210b1a5ba85b2835432a132b2518521b3214321502121303210
private theorem box21981_3_gram4_checked : box21981_3_gram4.checkToFrom row21981Orientation.signs (fun _ => false) box21981_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box21981_3_gram4_run (by decide +kernel)

def box21981_3_gram2 : Tree 12 := .split 0 0x0 1 2 (82735117237516) box21981_3_gram3 box21981_3_gram4
private theorem box21981_3_gram2_checked : box21981_3_gram2.checkToFrom row21981Orientation.signs (fun _ => false) box21981_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box21981_3_gram2_run box21981_3_gram2_left_eq box21981_3_gram2_right_eq box21981_3_gram3_checked box21981_3_gram4_checked

def box21981_3_gram0 : Tree 12 := .split 15 0x215321303210706421532130321021533210709421537490946021303210 0 7 (143338101032177) box21981_3_gram1 box21981_3_gram2
private theorem box21981_3_gram0_checked : box21981_3_gram0.checkToFrom row21981Orientation.signs (fun _ => false) box21981_3_start = true :=
  Tree.checkToFrom_split_eq box21981_3_gram0_run box21981_3_gram0_left_eq box21981_3_gram0_right_eq box21981_3_gram1_checked box21981_3_gram2_checked

def box21981_3 : CoherenceTree 12 := .box box21981_3_gram0

theorem box21981_3_checked : box21981_3.withAngles row21981Pattern row21981Orientation.signs row21981Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21981Pattern) (s := row21981Orientation.signs) (cuts := row21981Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21981_3_gram0)
    box21981_3_start_eq box21981_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
