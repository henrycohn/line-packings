module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23072_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box23072_1_start : Option (Grid 12) := box23072_1_startRows.map Grid.ofRows
private theorem box23072_1_start_eq : (some (angleStart row23072Pattern row23072Cuts (204157319045446, 204526754952379))) = box23072_1_start := by decide +kernel

private def box23072_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_start.bind (run row23072Orientation.signs 10 0x70647183426073856194a064215376a2a0626490))).map Grid.toRows)
private def box23072_1_gram0_run0 : Option (Grid 12) := box23072_1_gram0_run0Rows.map Grid.ofRows
private theorem box23072_1_gram0_run0_eq : (box23072_1_start.bind (run row23072Orientation.signs 10 0x70647183426073856194a064215376a2a0626490)) = box23072_1_gram0_run0 := by decide +kernel

private theorem box23072_1_gram0_run : box23072_1_start.bind (run row23072Orientation.signs 10 0x70647183426073856194a064215376a2a0626490) = box23072_1_gram0_run0 :=
  box23072_1_gram0_run0_eq

private def box23072_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram0_run0 0 0 1 11 (109603744591009) false).map Grid.toRows)
private def box23072_1_gram0_left : Option (Grid 12) := box23072_1_gram0_leftRows.map Grid.ofRows
private theorem box23072_1_gram0_left_eq : splitChild? row23072Orientation.signs box23072_1_gram0_run0 0 0 1 11 (109603744591009) false = box23072_1_gram0_left := by decide +kernel

private def box23072_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram0_run0 0 0 1 11 (109603744591009) true).map Grid.toRows)
private def box23072_1_gram0_right : Option (Grid 12) := box23072_1_gram0_rightRows.map Grid.ofRows
private theorem box23072_1_gram0_right_eq : splitChild? row23072Orientation.signs box23072_1_gram0_run0 0 0 1 11 (109603744591009) true = box23072_1_gram0_right := by decide +kernel

private def box23072_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram0_left.bind (run row23072Orientation.signs 26 0x65727532738571857532738575327385753250213210738521537532213032108253215321303210215321303210215321303210))).map Grid.toRows)
private def box23072_1_gram1_run0 : Option (Grid 12) := box23072_1_gram1_run0Rows.map Grid.ofRows
private theorem box23072_1_gram1_run0_eq : (box23072_1_gram0_left.bind (run row23072Orientation.signs 26 0x65727532738571857532738575327385753250213210738521537532213032108253215321303210215321303210215321303210)) = box23072_1_gram1_run0 := by decide +kernel

private theorem box23072_1_gram1_run : box23072_1_gram0_left.bind (run row23072Orientation.signs 26 0x65727532738571857532738575327385753250213210738521537532213032108253215321303210215321303210215321303210) = box23072_1_gram1_run0 :=
  box23072_1_gram1_run0_eq

private def box23072_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram1_run0 0 0 1 11 (62142239410324) false).map Grid.toRows)
private def box23072_1_gram1_left : Option (Grid 12) := box23072_1_gram1_leftRows.map Grid.ofRows
private theorem box23072_1_gram1_left_eq : splitChild? row23072Orientation.signs box23072_1_gram1_run0 0 0 1 11 (62142239410324) false = box23072_1_gram1_left := by decide +kernel

private def box23072_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram1_run0 0 0 1 11 (62142239410324) true).map Grid.toRows)
private def box23072_1_gram1_right : Option (Grid 12) := box23072_1_gram1_rightRows.map Grid.ofRows
private theorem box23072_1_gram1_right_eq : splitChild? row23072Orientation.signs box23072_1_gram1_run0 0 0 1 11 (62142239410324) true = box23072_1_gram1_right := by decide +kernel

private def box23072_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram1_left.bind (run row23072Orientation.signs 1 0xb751))).map Grid.toRows)
private def box23072_1_gram2_run0 : Option (Grid 12) := box23072_1_gram2_run0Rows.map Grid.ofRows
private theorem box23072_1_gram2_run0_eq : (box23072_1_gram1_left.bind (run row23072Orientation.signs 1 0xb751)) = box23072_1_gram2_run0 := by decide +kernel

private theorem box23072_1_gram2_run : box23072_1_gram1_left.bind (run row23072Orientation.signs 1 0xb751) = box23072_1_gram2_run0 :=
  box23072_1_gram2_run0_eq

private def box23072_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram2_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box23072_1_gram2_left : Option (Grid 12) := box23072_1_gram2_leftRows.map Grid.ofRows
private theorem box23072_1_gram2_left_eq : splitChild? row23072Orientation.signs box23072_1_gram2_run0 0 0 0 5 (161330786046403) false = box23072_1_gram2_left := by decide +kernel

private def box23072_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram2_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box23072_1_gram2_right : Option (Grid 12) := box23072_1_gram2_rightRows.map Grid.ofRows
private theorem box23072_1_gram2_right_eq : splitChild? row23072Orientation.signs box23072_1_gram2_run0 0 0 0 5 (161330786046403) true = box23072_1_gram2_right := by decide +kernel

private def box23072_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram2_left.bind (run row23072Orientation.signs 10 0x81baa1b8a8b7a164b781a1607153615221505310))).map Grid.toRows)
private def box23072_1_gram3_run0 : Option (Grid 12) := box23072_1_gram3_run0Rows.map Grid.ofRows
private theorem box23072_1_gram3_run0_eq : (box23072_1_gram2_left.bind (run row23072Orientation.signs 10 0x81baa1b8a8b7a164b781a1607153615221505310)) = box23072_1_gram3_run0 := by decide +kernel

private theorem box23072_1_gram3_run : box23072_1_gram2_left.bind (run row23072Orientation.signs 10 0x81baa1b8a8b7a164b781a1607153615221505310) = box23072_1_gram3_run0 :=
  box23072_1_gram3_run0_eq

def box23072_1_gram3 : Tree 12 := .close 10 0x81baa1b8a8b7a164b781a1607153615221505310
private theorem box23072_1_gram3_checked : box23072_1_gram3.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box23072_1_gram3_run (by decide +kernel)

private def box23072_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram2_right.bind (run row23072Orientation.signs 16 0x21b661b5b1a461a421303210a1b8a8b7b781b25121307153b4607385b0515310))).map Grid.toRows)
private def box23072_1_gram4_run0 : Option (Grid 12) := box23072_1_gram4_run0Rows.map Grid.ofRows
private theorem box23072_1_gram4_run0_eq : (box23072_1_gram2_right.bind (run row23072Orientation.signs 16 0x21b661b5b1a461a421303210a1b8a8b7b781b25121307153b4607385b0515310)) = box23072_1_gram4_run0 := by decide +kernel

private theorem box23072_1_gram4_run : box23072_1_gram2_right.bind (run row23072Orientation.signs 16 0x21b661b5b1a461a421303210a1b8a8b7b781b25121307153b4607385b0515310) = box23072_1_gram4_run0 :=
  box23072_1_gram4_run0_eq

def box23072_1_gram4 : Tree 12 := .close 16 0x21b661b5b1a461a421303210a1b8a8b7b781b25121307153b4607385b0515310
private theorem box23072_1_gram4_checked : box23072_1_gram4.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box23072_1_gram4_run (by decide +kernel)

def box23072_1_gram2 : Tree 12 := .split 1 0xb751 0 5 (161330786046403) box23072_1_gram3 box23072_1_gram4
private theorem box23072_1_gram2_checked : box23072_1_gram2.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box23072_1_gram2_run box23072_1_gram2_left_eq box23072_1_gram2_right_eq box23072_1_gram3_checked box23072_1_gram4_checked

private def box23072_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram1_right.bind (run row23072Orientation.signs 32 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164a5b1a851a58761b5a1646572a851a58761b576a26572a5b1a851a587a287a16476a2a851a587a28761b56572a851a58776a2a851a287a5b1a861a164a16061b5))).map Grid.toRows)
private def box23072_1_gram5_run0 : Option (Grid 12) := box23072_1_gram5_run0Rows.map Grid.ofRows
private theorem box23072_1_gram5_run0_eq : (box23072_1_gram1_right.bind (run row23072Orientation.signs 32 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164a5b1a851a58761b5a1646572a851a58761b576a26572a5b1a851a587a287a16476a2a851a587a28761b56572a851a58776a2a851a287a5b1a861a164a16061b5)) = box23072_1_gram5_run0 := by decide +kernel

private def box23072_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram5_run0.bind (run row23072Orientation.signs 14 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164))).map Grid.toRows)
private def box23072_1_gram5_run32 : Option (Grid 12) := box23072_1_gram5_run32Rows.map Grid.ofRows
private theorem box23072_1_gram5_run32_eq : (box23072_1_gram5_run0.bind (run row23072Orientation.signs 14 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164)) = box23072_1_gram5_run32 := by decide +kernel

private theorem box23072_1_gram5_run : box23072_1_gram1_right.bind (run row23072Orientation.signs 46 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164a5b1a851a58761b5a1646572a851a58761b576a26572a5b1a851a587a287a16476a2a851a587a28761b56572a851a58776a2a851a287a5b1a861a164a16061b5) = box23072_1_gram5_run32 :=
  run_from_eq row23072Orientation.signs 32 14 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164a5b1a851a58761b5a1646572a851a58761b576a26572a5b1a851a587a287a16476a2a851a587a28761b56572a851a58776a2a851a287a5b1a861a164a16061b5 box23072_1_gram5_run0_eq (box23072_1_gram5_run32_eq)

def box23072_1_gram5 : Tree 12 := .close 46 0x61b5b18565a461a485a154a181baa1b8a587a8b1a851a587a1b5a164a5b1a851a58761b5a1646572a851a58761b576a26572a5b1a851a587a287a16476a2a851a587a28761b56572a851a58776a2a851a287a5b1a861a164a16061b5
private theorem box23072_1_gram5_checked : box23072_1_gram5.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box23072_1_gram5_run (by decide +kernel)

def box23072_1_gram1 : Tree 12 := .split 26 0x65727532738571857532738575327385753250213210738521537532213032108253215321303210215321303210215321303210 1 11 (62142239410324) box23072_1_gram2 box23072_1_gram5
private theorem box23072_1_gram1_checked : box23072_1_gram1.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box23072_1_gram1_run box23072_1_gram1_left_eq box23072_1_gram1_right_eq box23072_1_gram2_checked box23072_1_gram5_checked

private def box23072_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram0_right.bind (run row23072Orientation.signs 25 0x7385718565727532738575327385753221303210738521537532321050212130321021533210215321303210215321303210))).map Grid.toRows)
private def box23072_1_gram6_run0 : Option (Grid 12) := box23072_1_gram6_run0Rows.map Grid.ofRows
private theorem box23072_1_gram6_run0_eq : (box23072_1_gram0_right.bind (run row23072Orientation.signs 25 0x7385718565727532738575327385753221303210738521537532321050212130321021533210215321303210215321303210)) = box23072_1_gram6_run0 := by decide +kernel

private theorem box23072_1_gram6_run : box23072_1_gram0_right.bind (run row23072Orientation.signs 25 0x7385718565727532738575327385753221303210738521537532321050212130321021533210215321303210215321303210) = box23072_1_gram6_run0 :=
  box23072_1_gram6_run0_eq

private def box23072_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram6_run0 0 0 1 11 (157065249771694) false).map Grid.toRows)
private def box23072_1_gram6_left : Option (Grid 12) := box23072_1_gram6_leftRows.map Grid.ofRows
private theorem box23072_1_gram6_left_eq : splitChild? row23072Orientation.signs box23072_1_gram6_run0 0 0 1 11 (157065249771694) false = box23072_1_gram6_left := by decide +kernel

private def box23072_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_1_gram6_run0 0 0 1 11 (157065249771694) true).map Grid.toRows)
private def box23072_1_gram6_right : Option (Grid 12) := box23072_1_gram6_rightRows.map Grid.ofRows
private theorem box23072_1_gram6_right_eq : splitChild? row23072Orientation.signs box23072_1_gram6_run0 0 0 1 11 (157065249771694) true = box23072_1_gram6_right := by decide +kernel

private def box23072_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram6_left.bind (run row23072Orientation.signs 16 0xa187a87571a4a5b1a8517460a587a1b5a851a587a5b1a861a16461b061b5b051))).map Grid.toRows)
private def box23072_1_gram7_run0 : Option (Grid 12) := box23072_1_gram7_run0Rows.map Grid.ofRows
private theorem box23072_1_gram7_run0_eq : (box23072_1_gram6_left.bind (run row23072Orientation.signs 16 0xa187a87571a4a5b1a8517460a587a1b5a851a587a5b1a861a16461b061b5b051)) = box23072_1_gram7_run0 := by decide +kernel

private theorem box23072_1_gram7_run : box23072_1_gram6_left.bind (run row23072Orientation.signs 16 0xa187a87571a4a5b1a8517460a587a1b5a851a587a5b1a861a16461b061b5b051) = box23072_1_gram7_run0 :=
  box23072_1_gram7_run0_eq

def box23072_1_gram7 : Tree 12 := .close 16 0xa187a87571a4a5b1a8517460a587a1b5a851a587a5b1a861a16461b061b5b051
private theorem box23072_1_gram7_checked : box23072_1_gram7.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box23072_1_gram7_run (by decide +kernel)

private def box23072_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_1_gram6_right.bind (run row23072Orientation.signs 22 0x10747164706461b264727162615242b1425161b0b4607460764074bab753b25365b254b1b451b351b251b051))).map Grid.toRows)
private def box23072_1_gram8_run0 : Option (Grid 12) := box23072_1_gram8_run0Rows.map Grid.ofRows
private theorem box23072_1_gram8_run0_eq : (box23072_1_gram6_right.bind (run row23072Orientation.signs 22 0x10747164706461b264727162615242b1425161b0b4607460764074bab753b25365b254b1b451b351b251b051)) = box23072_1_gram8_run0 := by decide +kernel

private theorem box23072_1_gram8_run : box23072_1_gram6_right.bind (run row23072Orientation.signs 22 0x10747164706461b264727162615242b1425161b0b4607460764074bab753b25365b254b1b451b351b251b051) = box23072_1_gram8_run0 :=
  box23072_1_gram8_run0_eq

def box23072_1_gram8 : Tree 12 := .close 22 0x10747164706461b264727162615242b1425161b0b4607460764074bab753b25365b254b1b451b351b251b051
private theorem box23072_1_gram8_checked : box23072_1_gram8.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box23072_1_gram8_run (by decide +kernel)

def box23072_1_gram6 : Tree 12 := .split 25 0x7385718565727532738575327385753221303210738521537532321050212130321021533210215321303210215321303210 1 11 (157065249771694) box23072_1_gram7 box23072_1_gram8
private theorem box23072_1_gram6_checked : box23072_1_gram6.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box23072_1_gram6_run box23072_1_gram6_left_eq box23072_1_gram6_right_eq box23072_1_gram7_checked box23072_1_gram8_checked

def box23072_1_gram0 : Tree 12 := .split 10 0x70647183426073856194a064215376a2a0626490 1 11 (109603744591009) box23072_1_gram1 box23072_1_gram6
private theorem box23072_1_gram0_checked : box23072_1_gram0.checkToFrom row23072Orientation.signs (fun _ => false) box23072_1_start = true :=
  Tree.checkToFrom_split_eq box23072_1_gram0_run box23072_1_gram0_left_eq box23072_1_gram0_right_eq box23072_1_gram1_checked box23072_1_gram6_checked

def box23072_1 : CoherenceTree 12 := .box box23072_1_gram0

theorem box23072_1_checked : box23072_1.withAngles row23072Pattern row23072Orientation.signs row23072Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23072Pattern) (s := row23072Orientation.signs) (cuts := row23072Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box23072_1_gram0)
    box23072_1_start_eq box23072_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
