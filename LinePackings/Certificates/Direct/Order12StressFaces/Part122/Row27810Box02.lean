module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (206004498580110, 206743370393976)))).map Grid.toRows)
private def box27810_2_start : Option (Grid 12) := box27810_2_startRows.map Grid.ofRows
private theorem box27810_2_start_eq : (some (angleStart row27810Pattern row27810Cuts (206004498580110, 206743370393976))) = box27810_2_start := by decide +kernel

private def box27810_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_start.bind (run row27810Orientation.signs 19 0x819387a1703173959874819387a184a1537173959874819387a186b49874715487a184a173a1))).map Grid.toRows)
private def box27810_2_gram0_run0 : Option (Grid 12) := box27810_2_gram0_run0Rows.map Grid.ofRows
private theorem box27810_2_gram0_run0_eq : (box27810_2_start.bind (run row27810Orientation.signs 19 0x819387a1703173959874819387a184a1537173959874819387a186b49874715487a184a173a1)) = box27810_2_gram0_run0 := by decide +kernel

private theorem box27810_2_gram0_run : box27810_2_start.bind (run row27810Orientation.signs 19 0x819387a1703173959874819387a184a1537173959874819387a186b49874715487a184a173a1) = box27810_2_gram0_run0 :=
  box27810_2_gram0_run0_eq

private def box27810_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_2_gram0_run0 0 0 0 7 (144696854923431) false).map Grid.toRows)
private def box27810_2_gram0_left : Option (Grid 12) := box27810_2_gram0_leftRows.map Grid.ofRows
private theorem box27810_2_gram0_left_eq : splitChild? row27810Orientation.signs box27810_2_gram0_run0 0 0 0 7 (144696854923431) false = box27810_2_gram0_left := by decide +kernel

private def box27810_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_2_gram0_run0 0 0 0 7 (144696854923431) true).map Grid.toRows)
private def box27810_2_gram0_right : Option (Grid 12) := box27810_2_gram0_rightRows.map Grid.ofRows
private theorem box27810_2_gram0_right_eq : splitChild? row27810Orientation.signs box27810_2_gram0_run0 0 0 0 7 (144696854923431) true = box27810_2_gram0_right := by decide +kernel

private def box27810_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_gram0_left.bind (run row27810Orientation.signs 24 0x703232a1a371a2717031a27021307320731032102187a095709582759053a071507182302130508787a1857180713270))).map Grid.toRows)
private def box27810_2_gram1_run0 : Option (Grid 12) := box27810_2_gram1_run0Rows.map Grid.ofRows
private theorem box27810_2_gram1_run0_eq : (box27810_2_gram0_left.bind (run row27810Orientation.signs 24 0x703232a1a371a2717031a27021307320731032102187a095709582759053a071507182302130508787a1857180713270)) = box27810_2_gram1_run0 := by decide +kernel

private theorem box27810_2_gram1_run : box27810_2_gram0_left.bind (run row27810Orientation.signs 24 0x703232a1a371a2717031a27021307320731032102187a095709582759053a071507182302130508787a1857180713270) = box27810_2_gram1_run0 :=
  box27810_2_gram1_run0_eq

def box27810_2_gram1 : Tree 12 := .close 24 0x703232a1a371a2717031a27021307320731032102187a095709582759053a071507182302130508787a1857180713270
private theorem box27810_2_gram1_checked : box27810_2_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_2_gram1_run (by decide +kernel)

private def box27810_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_gram0_right.bind (run row27810Orientation.signs 32 0x76848193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a1819353717395987487a184a181937094987487a184a15371407197317320))).map Grid.toRows)
private def box27810_2_gram2_run0 : Option (Grid 12) := box27810_2_gram2_run0Rows.map Grid.ofRows
private theorem box27810_2_gram2_run0_eq : (box27810_2_gram0_right.bind (run row27810Orientation.signs 32 0x76848193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a1819353717395987487a184a181937094987487a184a15371407197317320)) = box27810_2_gram2_run0 := by decide +kernel

private def box27810_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_gram2_run0.bind (run row27810Orientation.signs 2 0x76848193))).map Grid.toRows)
private def box27810_2_gram2_run32 : Option (Grid 12) := box27810_2_gram2_run32Rows.map Grid.ofRows
private theorem box27810_2_gram2_run32_eq : (box27810_2_gram2_run0.bind (run row27810Orientation.signs 2 0x76848193)) = box27810_2_gram2_run32 := by decide +kernel

private theorem box27810_2_gram2_run : box27810_2_gram0_right.bind (run row27810Orientation.signs 34 0x76848193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a1819353717395987487a184a181937094987487a184a15371407197317320) = box27810_2_gram2_run32 :=
  run_from_eq row27810Orientation.signs 32 2 0x76848193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a1819353717395987487a184a181937094987487a184a15371407197317320 box27810_2_gram2_run0_eq (box27810_2_gram2_run32_eq)

private def box27810_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_2_gram2_run32 0 0 0 7 (167065533469229) false).map Grid.toRows)
private def box27810_2_gram2_left : Option (Grid 12) := box27810_2_gram2_leftRows.map Grid.ofRows
private theorem box27810_2_gram2_left_eq : splitChild? row27810Orientation.signs box27810_2_gram2_run32 0 0 0 7 (167065533469229) false = box27810_2_gram2_left := by decide +kernel

private def box27810_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_2_gram2_run32 0 0 0 7 (167065533469229) true).map Grid.toRows)
private def box27810_2_gram2_right : Option (Grid 12) := box27810_2_gram2_rightRows.map Grid.ofRows
private theorem box27810_2_gram2_right_eq : splitChild? row27810Orientation.signs box27810_2_gram2_run32 0 0 0 7 (167065533469229) true = box27810_2_gram2_right := by decide +kernel

private def box27810_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_gram2_left.bind (run row27810Orientation.signs 32 0x648086b996b898b6806460729640864086b996b87684608460729640864086b996b87684608498748073607287a184a19640864086b996b876848193607296408640768498748073607287a184a176848193864098748073607287a184a1))).map Grid.toRows)
private def box27810_2_gram3_run0 : Option (Grid 12) := box27810_2_gram3_run0Rows.map Grid.ofRows
private theorem box27810_2_gram3_run0_eq : (box27810_2_gram2_left.bind (run row27810Orientation.signs 32 0x648086b996b898b6806460729640864086b996b87684608460729640864086b996b87684608498748073607287a184a19640864086b996b876848193607296408640768498748073607287a184a176848193864098748073607287a184a1)) = box27810_2_gram3_run0 := by decide +kernel

private def box27810_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_gram3_run0.bind (run row27810Orientation.signs 15 0x648086b996b898b6806460729640864086b996b876846084607296408640))).map Grid.toRows)
private def box27810_2_gram3_run32 : Option (Grid 12) := box27810_2_gram3_run32Rows.map Grid.ofRows
private theorem box27810_2_gram3_run32_eq : (box27810_2_gram3_run0.bind (run row27810Orientation.signs 15 0x648086b996b898b6806460729640864086b996b876846084607296408640)) = box27810_2_gram3_run32 := by decide +kernel

private theorem box27810_2_gram3_run : box27810_2_gram2_left.bind (run row27810Orientation.signs 47 0x648086b996b898b6806460729640864086b996b87684608460729640864086b996b87684608498748073607287a184a19640864086b996b876848193607296408640768498748073607287a184a176848193864098748073607287a184a1) = box27810_2_gram3_run32 :=
  run_from_eq row27810Orientation.signs 32 15 0x648086b996b898b6806460729640864086b996b87684608460729640864086b996b87684608498748073607287a184a19640864086b996b876848193607296408640768498748073607287a184a176848193864098748073607287a184a1 box27810_2_gram3_run0_eq (box27810_2_gram3_run32_eq)

def box27810_2_gram3 : Tree 12 := .close 47 0x648086b996b898b6806460729640864086b996b87684608460729640864086b996b87684608498748073607287a184a19640864086b996b876848193607296408640768498748073607287a184a176848193864098748073607287a184a1
private theorem box27810_2_gram3_checked : box27810_2_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box27810_2_gram3_run (by decide +kernel)

private def box27810_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_2_gram2_right.bind (run row27810Orientation.signs 12 0x86b996b898b6987497535371964086408073607240717320))).map Grid.toRows)
private def box27810_2_gram4_run0 : Option (Grid 12) := box27810_2_gram4_run0Rows.map Grid.ofRows
private theorem box27810_2_gram4_run0_eq : (box27810_2_gram2_right.bind (run row27810Orientation.signs 12 0x86b996b898b6987497535371964086408073607240717320)) = box27810_2_gram4_run0 := by decide +kernel

private theorem box27810_2_gram4_run : box27810_2_gram2_right.bind (run row27810Orientation.signs 12 0x86b996b898b6987497535371964086408073607240717320) = box27810_2_gram4_run0 :=
  box27810_2_gram4_run0_eq

def box27810_2_gram4 : Tree 12 := .close 12 0x86b996b898b6987497535371964086408073607240717320
private theorem box27810_2_gram4_checked : box27810_2_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box27810_2_gram4_run (by decide +kernel)

def box27810_2_gram2 : Tree 12 := .split 34 0x76848193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a1819353717395987487a184a181937094987487a184a15371407197317320 0 7 (167065533469229) box27810_2_gram3 box27810_2_gram4
private theorem box27810_2_gram2_checked : box27810_2_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27810_2_gram2_run box27810_2_gram2_left_eq box27810_2_gram2_right_eq box27810_2_gram3_checked box27810_2_gram4_checked

def box27810_2_gram0 : Tree 12 := .split 19 0x819387a1703173959874819387a184a1537173959874819387a186b49874715487a184a173a1 0 7 (144696854923431) box27810_2_gram1 box27810_2_gram2
private theorem box27810_2_gram0_checked : box27810_2_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_2_start = true :=
  Tree.checkToFrom_split_eq box27810_2_gram0_run box27810_2_gram0_left_eq box27810_2_gram0_right_eq box27810_2_gram1_checked box27810_2_gram2_checked

def box27810_2 : CoherenceTree 12 := .box box27810_2_gram0

theorem box27810_2_checked : box27810_2.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (206004498580110, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206743370393976)) (t := box27810_2_gram0)
    box27810_2_start_eq box27810_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
