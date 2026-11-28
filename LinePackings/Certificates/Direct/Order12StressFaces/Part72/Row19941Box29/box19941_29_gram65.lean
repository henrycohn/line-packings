module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_29_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram64_left.bind (run row19941Orientation.signs 4 0x8173615387b381b3))).map Grid.toRows)
private def box19941_29_gram65_run0 : Option (Grid 12) := box19941_29_gram65_run0Rows.map Grid.ofRows
private theorem box19941_29_gram65_run0_eq : (box19941_29_gram64_left.bind (run row19941Orientation.signs 4 0x8173615387b381b3)) = box19941_29_gram65_run0 := by decide +kernel

private theorem box19941_29_gram65_run : box19941_29_gram64_left.bind (run row19941Orientation.signs 4 0x8173615387b381b3) = box19941_29_gram65_run0 :=
  box19941_29_gram65_run0_eq

private def box19941_29_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram65_run0 0 0 1 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram65_left : Option (Grid 12) := box19941_29_gram65_leftRows.map Grid.ofRows
private theorem box19941_29_gram65_left_eq : splitChild? row19941Orientation.signs box19941_29_gram65_run0 0 0 1 11 (63077555366089) false = box19941_29_gram65_left := by decide +kernel

private def box19941_29_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram65_run0 0 0 1 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram65_right : Option (Grid 12) := box19941_29_gram65_rightRows.map Grid.ofRows
private theorem box19941_29_gram65_right_eq : splitChild? row19941Orientation.signs box19941_29_gram65_run0 0 0 1 11 (63077555366089) true = box19941_29_gram65_right := by decide +kernel

private def box19941_29_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram65_left.bind (run row19941Orientation.signs 7 0x708165b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram66_run0 : Option (Grid 12) := box19941_29_gram66_run0Rows.map Grid.ofRows
private theorem box19941_29_gram66_run0_eq : (box19941_29_gram65_left.bind (run row19941Orientation.signs 7 0x708165b2b652b671b251b731b031)) = box19941_29_gram66_run0 := by decide +kernel

private theorem box19941_29_gram66_run : box19941_29_gram65_left.bind (run row19941Orientation.signs 7 0x708165b2b652b671b251b731b031) = box19941_29_gram66_run0 :=
  box19941_29_gram66_run0_eq

private def box19941_29_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram66_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram66_left : Option (Grid 12) := box19941_29_gram66_leftRows.map Grid.ofRows
private theorem box19941_29_gram66_left_eq : splitChild? row19941Orientation.signs box19941_29_gram66_run0 0 0 4 11 (40577268231256) false = box19941_29_gram66_left := by decide +kernel

private def box19941_29_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram66_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram66_right : Option (Grid 12) := box19941_29_gram66_rightRows.map Grid.ofRows
private theorem box19941_29_gram66_right_eq : splitChild? row19941Orientation.signs box19941_29_gram66_run0 0 0 4 11 (40577268231256) true = box19941_29_gram66_right := by decide +kernel

private def box19941_29_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram66_left.bind (run row19941Orientation.signs 2 0xa1b454b1))).map Grid.toRows)
private def box19941_29_gram67_run0 : Option (Grid 12) := box19941_29_gram67_run0Rows.map Grid.ofRows
private theorem box19941_29_gram67_run0_eq : (box19941_29_gram66_left.bind (run row19941Orientation.signs 2 0xa1b454b1)) = box19941_29_gram67_run0 := by decide +kernel

private theorem box19941_29_gram67_run : box19941_29_gram66_left.bind (run row19941Orientation.signs 2 0xa1b454b1) = box19941_29_gram67_run0 :=
  box19941_29_gram67_run0_eq

private def box19941_29_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram67_run0 0 0 3 11 (-136203488554299) false).map Grid.toRows)
private def box19941_29_gram67_left : Option (Grid 12) := box19941_29_gram67_leftRows.map Grid.ofRows
private theorem box19941_29_gram67_left_eq : splitChild? row19941Orientation.signs box19941_29_gram67_run0 0 0 3 11 (-136203488554299) false = box19941_29_gram67_left := by decide +kernel

private def box19941_29_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram67_run0 0 0 3 11 (-136203488554299) true).map Grid.toRows)
private def box19941_29_gram67_right : Option (Grid 12) := box19941_29_gram67_rightRows.map Grid.ofRows
private theorem box19941_29_gram67_right_eq : splitChild? row19941Orientation.signs box19941_29_gram67_run0 0 0 3 11 (-136203488554299) true = box19941_29_gram67_right := by decide +kernel

private def box19941_29_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram67_left.bind (run row19941Orientation.signs 29 0x105353625021213032102153536232102153536221303210215353623210215353626532213063203210215353412130321043ba2153a3b153b1))).map Grid.toRows)
private def box19941_29_gram68_run0 : Option (Grid 12) := box19941_29_gram68_run0Rows.map Grid.ofRows
private theorem box19941_29_gram68_run0_eq : (box19941_29_gram67_left.bind (run row19941Orientation.signs 29 0x105353625021213032102153536232102153536221303210215353623210215353626532213063203210215353412130321043ba2153a3b153b1)) = box19941_29_gram68_run0 := by decide +kernel

private theorem box19941_29_gram68_run : box19941_29_gram67_left.bind (run row19941Orientation.signs 29 0x105353625021213032102153536232102153536221303210215353623210215353626532213063203210215353412130321043ba2153a3b153b1) = box19941_29_gram68_run0 :=
  box19941_29_gram68_run0_eq

def box19941_29_gram68 : Tree 12 := .close 29 0x105353625021213032102153536232102153536221303210215353623210215353626532213063203210215353412130321043ba2153a3b153b1
private theorem box19941_29_gram68_checked : box19941_29_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram67_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram68_run (by decide +kernel)

private def box19941_29_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram67_right.bind (run row19941Orientation.signs 12 0x60b4718381732153605250b140b17081534143ba87b3b073))).map Grid.toRows)
private def box19941_29_gram69_run0 : Option (Grid 12) := box19941_29_gram69_run0Rows.map Grid.ofRows
private theorem box19941_29_gram69_run0_eq : (box19941_29_gram67_right.bind (run row19941Orientation.signs 12 0x60b4718381732153605250b140b17081534143ba87b3b073)) = box19941_29_gram69_run0 := by decide +kernel

private theorem box19941_29_gram69_run : box19941_29_gram67_right.bind (run row19941Orientation.signs 12 0x60b4718381732153605250b140b17081534143ba87b3b073) = box19941_29_gram69_run0 :=
  box19941_29_gram69_run0_eq

private def box19941_29_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram69_run0 0 0 1 11 (57452483582381) false).map Grid.toRows)
private def box19941_29_gram69_left : Option (Grid 12) := box19941_29_gram69_leftRows.map Grid.ofRows
private theorem box19941_29_gram69_left_eq : splitChild? row19941Orientation.signs box19941_29_gram69_run0 0 0 1 11 (57452483582381) false = box19941_29_gram69_left := by decide +kernel

private def box19941_29_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram69_run0 0 0 1 11 (57452483582381) true).map Grid.toRows)
private def box19941_29_gram69_right : Option (Grid 12) := box19941_29_gram69_rightRows.map Grid.ofRows
private theorem box19941_29_gram69_right_eq : splitChild? row19941Orientation.signs box19941_29_gram69_run0 0 0 1 11 (57452483582381) true = box19941_29_gram69_right := by decide +kernel

private def box19941_29_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram69_left.bind (run row19941Orientation.signs 32 0x81308094906260526532635190419231803184b061b02130321060b49384918484b381b380b32153b6526052653264b153b143b150b140b1b671b251b731b0312130632061203210))).map Grid.toRows)
private def box19941_29_gram70_run0 : Option (Grid 12) := box19941_29_gram70_run0Rows.map Grid.ofRows
private theorem box19941_29_gram70_run0_eq : (box19941_29_gram69_left.bind (run row19941Orientation.signs 32 0x81308094906260526532635190419231803184b061b02130321060b49384918484b381b380b32153b6526052653264b153b143b150b140b1b671b251b731b0312130632061203210)) = box19941_29_gram70_run0 := by decide +kernel

private def box19941_29_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram70_run0.bind (run row19941Orientation.signs 4 0x8130809490626052))).map Grid.toRows)
private def box19941_29_gram70_run32 : Option (Grid 12) := box19941_29_gram70_run32Rows.map Grid.ofRows
private theorem box19941_29_gram70_run32_eq : (box19941_29_gram70_run0.bind (run row19941Orientation.signs 4 0x8130809490626052)) = box19941_29_gram70_run32 := by decide +kernel

private theorem box19941_29_gram70_run : box19941_29_gram69_left.bind (run row19941Orientation.signs 36 0x81308094906260526532635190419231803184b061b02130321060b49384918484b381b380b32153b6526052653264b153b143b150b140b1b671b251b731b0312130632061203210) = box19941_29_gram70_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x81308094906260526532635190419231803184b061b02130321060b49384918484b381b380b32153b6526052653264b153b143b150b140b1b671b251b731b0312130632061203210 box19941_29_gram70_run0_eq (box19941_29_gram70_run32_eq)

def box19941_29_gram70 : Tree 12 := .close 36 0x81308094906260526532635190419231803184b061b02130321060b49384918484b381b380b32153b6526052653264b153b143b150b140b1b671b251b731b0312130632061203210
private theorem box19941_29_gram70_checked : box19941_29_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram70_run (by decide +kernel)

private def box19941_29_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram69_right.bind (run row19941Orientation.signs 32 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b15341403184b064b021303210a1b4a0b4a8b3a1b381b3a0b3b0732153a043b6526052653254b1a3b163b153b143b150b140b1b671b251b731b031213061203210))).map Grid.toRows)
private def box19941_29_gram71_run0 : Option (Grid 12) := box19941_29_gram71_run0Rows.map Grid.ofRows
private theorem box19941_29_gram71_run0_eq : (box19941_29_gram69_right.bind (run row19941Orientation.signs 32 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b15341403184b064b021303210a1b4a0b4a8b3a1b381b3a0b3b0732153a043b6526052653254b1a3b163b153b143b150b140b1b671b251b731b031213061203210)) = box19941_29_gram71_run0 := by decide +kernel

private def box19941_29_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram71_run0.bind (run row19941Orientation.signs 31 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b1))).map Grid.toRows)
private def box19941_29_gram71_run32 : Option (Grid 12) := box19941_29_gram71_run32Rows.map Grid.ofRows
private theorem box19941_29_gram71_run32_eq : (box19941_29_gram71_run0.bind (run row19941Orientation.signs 31 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b1)) = box19941_29_gram71_run32 := by decide +kernel

private theorem box19941_29_gram71_run : box19941_29_gram69_right.bind (run row19941Orientation.signs 63 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b15341403184b064b021303210a1b4a0b4a8b3a1b381b3a0b3b0732153a043b6526052653254b1a3b163b153b143b150b140b1b671b251b731b031213061203210) = box19941_29_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b15341403184b064b021303210a1b4a0b4a8b3a1b381b3a0b3b0732153a043b6526052653254b1a3b163b153b143b150b140b1b671b251b731b031213061203210 box19941_29_gram71_run0_eq (box19941_29_gram71_run32_eq)

def box19941_29_gram71 : Tree 12 := .close 63 0x809480a39062605250b1a051923184b02130321060b49384918480a3b0732153536284b0b6802130321043ba8694a8b3b7a380a321536052a5b1a3b150b15341403184b064b021303210a1b4a0b4a8b3a1b381b3a0b3b0732153a043b6526052653254b1a3b163b153b143b150b140b1b671b251b731b031213061203210
private theorem box19941_29_gram71_checked : box19941_29_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram71_run (by decide +kernel)

def box19941_29_gram69 : Tree 12 := .split 12 0x60b4718381732153605250b140b17081534143ba87b3b073 1 11 (57452483582381) box19941_29_gram70 box19941_29_gram71
private theorem box19941_29_gram69_checked : box19941_29_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram67_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram69_run box19941_29_gram69_left_eq box19941_29_gram69_right_eq box19941_29_gram70_checked box19941_29_gram71_checked

def box19941_29_gram67 : Tree 12 := .split 2 0xa1b454b1 3 11 (-136203488554299) box19941_29_gram68 box19941_29_gram69
private theorem box19941_29_gram67_checked : box19941_29_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram66_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram67_run box19941_29_gram67_left_eq box19941_29_gram67_right_eq box19941_29_gram68_checked box19941_29_gram69_checked

private def box19941_29_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram66_right.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_29_gram72_run0 : Option (Grid 12) := box19941_29_gram72_run0Rows.map Grid.ofRows
private theorem box19941_29_gram72_run0_eq : (box19941_29_gram66_right.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_29_gram72_run0 := by decide +kernel

private theorem box19941_29_gram72_run : box19941_29_gram66_right.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_29_gram72_run0 :=
  box19941_29_gram72_run0_eq

private def box19941_29_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram72_run0 0 0 3 11 (-136203488554299) false).map Grid.toRows)
private def box19941_29_gram72_left : Option (Grid 12) := box19941_29_gram72_leftRows.map Grid.ofRows
private theorem box19941_29_gram72_left_eq : splitChild? row19941Orientation.signs box19941_29_gram72_run0 0 0 3 11 (-136203488554299) false = box19941_29_gram72_left := by decide +kernel

private def box19941_29_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram72_run0 0 0 3 11 (-136203488554299) true).map Grid.toRows)
private def box19941_29_gram72_right : Option (Grid 12) := box19941_29_gram72_rightRows.map Grid.ofRows
private theorem box19941_29_gram72_right_eq : splitChild? row19941Orientation.signs box19941_29_gram72_run0 0 0 3 11 (-136203488554299) true = box19941_29_gram72_right := by decide +kernel

private def box19941_29_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram72_left.bind (run row19941Orientation.signs 31 0x20515031502121303210215353622130321021535362213032102153536221303210215353626532213032102153213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_29_gram73_run0 : Option (Grid 12) := box19941_29_gram73_run0Rows.map Grid.ofRows
private theorem box19941_29_gram73_run0_eq : (box19941_29_gram72_left.bind (run row19941Orientation.signs 31 0x20515031502121303210215353622130321021535362213032102153536221303210215353626532213032102153213063203210215321303210215353b1)) = box19941_29_gram73_run0 := by decide +kernel

private theorem box19941_29_gram73_run : box19941_29_gram72_left.bind (run row19941Orientation.signs 31 0x20515031502121303210215353622130321021535362213032102153536221303210215353626532213032102153213063203210215321303210215353b1) = box19941_29_gram73_run0 :=
  box19941_29_gram73_run0_eq

def box19941_29_gram73 : Tree 12 := .close 31 0x20515031502121303210215353622130321021535362213032102153536221303210215353626532213032102153213063203210215321303210215353b1
private theorem box19941_29_gram73_checked : box19941_29_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram73_run (by decide +kernel)

private def box19941_29_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram72_right.bind (run row19941Orientation.signs 7 0x7183605250b1708187b381b3b073))).map Grid.toRows)
private def box19941_29_gram74_run0 : Option (Grid 12) := box19941_29_gram74_run0Rows.map Grid.ofRows
private theorem box19941_29_gram74_run0_eq : (box19941_29_gram72_right.bind (run row19941Orientation.signs 7 0x7183605250b1708187b381b3b073)) = box19941_29_gram74_run0 := by decide +kernel

private theorem box19941_29_gram74_run : box19941_29_gram72_right.bind (run row19941Orientation.signs 7 0x7183605250b1708187b381b3b073) = box19941_29_gram74_run0 :=
  box19941_29_gram74_run0_eq

private def box19941_29_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram74_run0 0 0 4 11 (46202340014964) false).map Grid.toRows)
private def box19941_29_gram74_left : Option (Grid 12) := box19941_29_gram74_leftRows.map Grid.ofRows
private theorem box19941_29_gram74_left_eq : splitChild? row19941Orientation.signs box19941_29_gram74_run0 0 0 4 11 (46202340014964) false = box19941_29_gram74_left := by decide +kernel

private def box19941_29_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram74_run0 0 0 4 11 (46202340014964) true).map Grid.toRows)
private def box19941_29_gram74_right : Option (Grid 12) := box19941_29_gram74_rightRows.map Grid.ofRows
private theorem box19941_29_gram74_right_eq : splitChild? row19941Orientation.signs box19941_29_gram74_run0 0 0 4 11 (46202340014964) true = box19941_29_gram74_right := by decide +kernel

private def box19941_29_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram74_left.bind (run row19941Orientation.signs 11 0x904143ba63b89184a8b3a3b184b064b0a1b4a0b440b1))).map Grid.toRows)
private def box19941_29_gram75_run0 : Option (Grid 12) := box19941_29_gram75_run0Rows.map Grid.ofRows
private theorem box19941_29_gram75_run0_eq : (box19941_29_gram74_left.bind (run row19941Orientation.signs 11 0x904143ba63b89184a8b3a3b184b064b0a1b4a0b440b1)) = box19941_29_gram75_run0 := by decide +kernel

private theorem box19941_29_gram75_run : box19941_29_gram74_left.bind (run row19941Orientation.signs 11 0x904143ba63b89184a8b3a3b184b064b0a1b4a0b440b1) = box19941_29_gram75_run0 :=
  box19941_29_gram75_run0_eq

private def box19941_29_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram75_run0 0 0 1 11 (57452483582381) false).map Grid.toRows)
private def box19941_29_gram75_left : Option (Grid 12) := box19941_29_gram75_leftRows.map Grid.ofRows
private theorem box19941_29_gram75_left_eq : splitChild? row19941Orientation.signs box19941_29_gram75_run0 0 0 1 11 (57452483582381) false = box19941_29_gram75_left := by decide +kernel

private def box19941_29_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram75_run0 0 0 1 11 (57452483582381) true).map Grid.toRows)
private def box19941_29_gram75_right : Option (Grid 12) := box19941_29_gram75_rightRows.map Grid.ofRows
private theorem box19941_29_gram75_right_eq : splitChild? row19941Orientation.signs box19941_29_gram75_run0 0 0 1 11 (57452483582381) true = box19941_29_gram75_right := by decide +kernel

private def box19941_29_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram75_left.bind (run row19941Orientation.signs 32 0x906490626052653264b16351923161b0b6802130321061b460b4869493849184908484b381b380a32153b65260526532a3b153b143b1a0b150b140b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_29_gram76_run0 : Option (Grid 12) := box19941_29_gram76_run0Rows.map Grid.ofRows
private theorem box19941_29_gram76_run0_eq : (box19941_29_gram75_left.bind (run row19941Orientation.signs 32 0x906490626052653264b16351923161b0b6802130321061b460b4869493849184908484b381b380a32153b65260526532a3b153b143b1a0b150b140b1b671b251b731b0316120)) = box19941_29_gram76_run0 := by decide +kernel

private def box19941_29_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram76_run0.bind (run row19941Orientation.signs 3 0x906490626052))).map Grid.toRows)
private def box19941_29_gram76_run32 : Option (Grid 12) := box19941_29_gram76_run32Rows.map Grid.ofRows
private theorem box19941_29_gram76_run32_eq : (box19941_29_gram76_run0.bind (run row19941Orientation.signs 3 0x906490626052)) = box19941_29_gram76_run32 := by decide +kernel

private theorem box19941_29_gram76_run : box19941_29_gram75_left.bind (run row19941Orientation.signs 35 0x906490626052653264b16351923161b0b6802130321061b460b4869493849184908484b381b380a32153b65260526532a3b153b143b1a0b150b140b1b671b251b731b0316120) = box19941_29_gram76_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x906490626052653264b16351923161b0b6802130321061b460b4869493849184908484b381b380a32153b65260526532a3b153b143b1a0b150b140b1b671b251b731b0316120 box19941_29_gram76_run0_eq (box19941_29_gram76_run32_eq)

def box19941_29_gram76 : Tree 12 := .close 35 0x906490626052653264b16351923161b0b6802130321061b460b4869493849184908484b381b380a32153b65260526532a3b153b143b1a0b150b140b1b671b251b731b0316120
private theorem box19941_29_gram76_checked : box19941_29_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram76_run (by decide +kernel)

private def box19941_29_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram75_right.bind (run row19941Orientation.signs 32 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1b671b251a051534184b021306120321043baa5b4a1b461b4a0b460b4a8b381b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_29_gram77_run0 : Option (Grid 12) := box19941_29_gram77_run0Rows.map Grid.ofRows
private theorem box19941_29_gram77_run0_eq : (box19941_29_gram75_right.bind (run row19941Orientation.signs 32 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1b671b251a051534184b021306120321043baa5b4a1b461b4a0b460b4a8b381b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b0316120)) = box19941_29_gram77_run0 := by decide +kernel

private def box19941_29_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram77_run0.bind (run row19941Orientation.signs 32 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1))).map Grid.toRows)
private def box19941_29_gram77_run32 : Option (Grid 12) := box19941_29_gram77_run32Rows.map Grid.ofRows
private theorem box19941_29_gram77_run32_eq : (box19941_29_gram77_run0.bind (run row19941Orientation.signs 32 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1)) = box19941_29_gram77_run32 := by decide +kernel

private theorem box19941_29_gram77_run : box19941_29_gram75_right.bind (run row19941Orientation.signs 64 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1b671b251a051534184b021306120321043baa5b4a1b461b4a0b460b4a8b381b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b0316120) = box19941_29_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 32 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1b671b251a051534184b021306120321043baa5b4a1b461b4a0b460b4a8b381b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b0316120 box19941_29_gram77_run0_eq (box19941_29_gram77_run32_eq)

def box19941_29_gram77 : Tree 12 := .close 64 0x908480a3906292b18490b980b9402130b26560b49062a051923184b0b6803210a0b460b48694938491849084a8b380a321536052653264b1a3b163b150b140b1b671b251a051534184b021306120321043baa5b4a1b461b4a0b460b4a8b381b380a3b0732153b65254b1a3b153b143b1a0b150b140b1b671b251b731b0316120
private theorem box19941_29_gram77_checked : box19941_29_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram77_run (by decide +kernel)

def box19941_29_gram75 : Tree 12 := .split 11 0x904143ba63b89184a8b3a3b184b064b0a1b4a0b440b1 1 11 (57452483582381) box19941_29_gram76 box19941_29_gram77
private theorem box19941_29_gram75_checked : box19941_29_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram75_run box19941_29_gram75_left_eq box19941_29_gram75_right_eq box19941_29_gram76_checked box19941_29_gram77_checked

private def box19941_29_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram74_right.bind (run row19941Orientation.signs 15 0x63b8b671904164b0612060b49184b67184b0612043baa9b4a1b460b440b1))).map Grid.toRows)
private def box19941_29_gram78_run0 : Option (Grid 12) := box19941_29_gram78_run0Rows.map Grid.ofRows
private theorem box19941_29_gram78_run0_eq : (box19941_29_gram74_right.bind (run row19941Orientation.signs 15 0x63b8b671904164b0612060b49184b67184b0612043baa9b4a1b460b440b1)) = box19941_29_gram78_run0 := by decide +kernel

private theorem box19941_29_gram78_run : box19941_29_gram74_right.bind (run row19941Orientation.signs 15 0x63b8b671904164b0612060b49184b67184b0612043baa9b4a1b460b440b1) = box19941_29_gram78_run0 :=
  box19941_29_gram78_run0_eq

private def box19941_29_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram78_run0 0 0 1 11 (57452483582381) false).map Grid.toRows)
private def box19941_29_gram78_left : Option (Grid 12) := box19941_29_gram78_leftRows.map Grid.ofRows
private theorem box19941_29_gram78_left_eq : splitChild? row19941Orientation.signs box19941_29_gram78_run0 0 0 1 11 (57452483582381) false = box19941_29_gram78_left := by decide +kernel

private def box19941_29_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram78_run0 0 0 1 11 (57452483582381) true).map Grid.toRows)
private def box19941_29_gram78_right : Option (Grid 12) := box19941_29_gram78_rightRows.map Grid.ofRows
private theorem box19941_29_gram78_right_eq : splitChild? row19941Orientation.signs box19941_29_gram78_run0 0 0 1 11 (57452483582381) true = box19941_29_gram78_right := by decide +kernel

private def box19941_29_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram78_left.bind (run row19941Orientation.signs 32 0x906490626052653264b160b1b671923161b063a0b6803240a63021306320321071ba42b5b265a3b4a1b461b4a0b460b4869493849184908484b381b380b32153b6526052653254b1a3b153b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram79_run0 : Option (Grid 12) := box19941_29_gram79_run0Rows.map Grid.ofRows
private theorem box19941_29_gram79_run0_eq : (box19941_29_gram78_left.bind (run row19941Orientation.signs 32 0x906490626052653264b160b1b671923161b063a0b6803240a63021306320321071ba42b5b265a3b4a1b461b4a0b460b4869493849184908484b381b380b32153b6526052653254b1a3b153b143b150b140b1b671b251b731b031)) = box19941_29_gram79_run0 := by decide +kernel

private def box19941_29_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram79_run0.bind (run row19941Orientation.signs 13 0x906490626052653264b160b1b671923161b063a0b6803240a630))).map Grid.toRows)
private def box19941_29_gram79_run32 : Option (Grid 12) := box19941_29_gram79_run32Rows.map Grid.ofRows
private theorem box19941_29_gram79_run32_eq : (box19941_29_gram79_run0.bind (run row19941Orientation.signs 13 0x906490626052653264b160b1b671923161b063a0b6803240a630)) = box19941_29_gram79_run32 := by decide +kernel

private theorem box19941_29_gram79_run : box19941_29_gram78_left.bind (run row19941Orientation.signs 45 0x906490626052653264b160b1b671923161b063a0b6803240a63021306320321071ba42b5b265a3b4a1b461b4a0b460b4869493849184908484b381b380b32153b6526052653254b1a3b153b143b150b140b1b671b251b731b031) = box19941_29_gram79_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x906490626052653264b160b1b671923161b063a0b6803240a63021306320321071ba42b5b265a3b4a1b461b4a0b460b4869493849184908484b381b380b32153b6526052653254b1a3b153b143b150b140b1b671b251b731b031 box19941_29_gram79_run0_eq (box19941_29_gram79_run32_eq)

def box19941_29_gram79 : Tree 12 := .close 45 0x906490626052653264b160b1b671923161b063a0b6803240a63021306320321071ba42b5b265a3b4a1b461b4a0b460b4869493849184908484b381b380b32153b6526052653254b1a3b153b143b150b140b1b671b251b731b031
private theorem box19941_29_gram79_checked : box19941_29_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram79_run (by decide +kernel)

private def box19941_29_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram78_right.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084a8b380a3a253215360526532a3b150b140b1b671a051904184b0612071baa2b5a5b4a1b460b49184a8b381b3b07354b1a3b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram80_run0 : Option (Grid 12) := box19941_29_gram80_run0Rows.map Grid.ofRows
private theorem box19941_29_gram80_run0_eq : (box19941_29_gram78_right.bind (run row19941Orientation.signs 32 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084a8b380a3a253215360526532a3b150b140b1b671a051904184b0612071baa2b5a5b4a1b460b49184a8b381b3b07354b1a3b153b150b140b1b671b251b731b031)) = box19941_29_gram80_run0 := by decide +kernel

private def box19941_29_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram80_run0.bind (run row19941Orientation.signs 29 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084))).map Grid.toRows)
private def box19941_29_gram80_run32 : Option (Grid 12) := box19941_29_gram80_run32Rows.map Grid.ofRows
private theorem box19941_29_gram80_run32_eq : (box19941_29_gram80_run0.bind (run row19941Orientation.signs 29 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084)) = box19941_29_gram80_run32 := by decide +kernel

private theorem box19941_29_gram80_run : box19941_29_gram78_right.bind (run row19941Orientation.signs 61 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084a8b380a3a253215360526532a3b150b140b1b671a051904184b0612071baa2b5a5b4a1b460b49184a8b381b3b07354b1a3b153b150b140b1b671b251b731b031) = box19941_29_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084a8b380a3a253215360526532a3b150b140b1b671a051904184b0612071baa2b5a5b4a1b460b49184a8b381b3b07354b1a3b153b150b140b1b671b251b731b031 box19941_29_gram80_run0_eq (box19941_29_gram80_run32_eq)

def box19941_29_gram80 : Tree 12 := .close 61 0x8094906292b1b25184b0b980b94021303210b26560b4918480a321539062653263b192a1b671a05184b0a940213061203210a0b460b491849084a8b380a3a253215360526532a3b150b140b1b671a051904184b0612071baa2b5a5b4a1b460b49184a8b381b3b07354b1a3b153b150b140b1b671b251b731b031
private theorem box19941_29_gram80_checked : box19941_29_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram80_run (by decide +kernel)

def box19941_29_gram78 : Tree 12 := .split 15 0x63b8b671904164b0612060b49184b67184b0612043baa9b4a1b460b440b1 1 11 (57452483582381) box19941_29_gram79 box19941_29_gram80
private theorem box19941_29_gram78_checked : box19941_29_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram74_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram78_run box19941_29_gram78_left_eq box19941_29_gram78_right_eq box19941_29_gram79_checked box19941_29_gram80_checked

def box19941_29_gram74 : Tree 12 := .split 7 0x7183605250b1708187b381b3b073 4 11 (46202340014964) box19941_29_gram75 box19941_29_gram78
private theorem box19941_29_gram74_checked : box19941_29_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram72_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram74_run box19941_29_gram74_left_eq box19941_29_gram74_right_eq box19941_29_gram75_checked box19941_29_gram78_checked

def box19941_29_gram72 : Tree 12 := .split 2 0xa051a1b4 3 11 (-136203488554299) box19941_29_gram73 box19941_29_gram74
private theorem box19941_29_gram72_checked : box19941_29_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram66_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram72_run box19941_29_gram72_left_eq box19941_29_gram72_right_eq box19941_29_gram73_checked box19941_29_gram74_checked

def box19941_29_gram66 : Tree 12 := .split 7 0x708165b2b652b671b251b731b031 4 11 (40577268231256) box19941_29_gram67 box19941_29_gram72
private theorem box19941_29_gram66_checked : box19941_29_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram66_run box19941_29_gram66_left_eq box19941_29_gram66_right_eq box19941_29_gram67_checked box19941_29_gram72_checked

private def box19941_29_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram65_right.bind (run row19941Orientation.signs 30 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130321021532130321063b8215353b1b671b731))).map Grid.toRows)
private def box19941_29_gram81_run0 : Option (Grid 12) := box19941_29_gram81_run0Rows.map Grid.ofRows
private theorem box19941_29_gram81_run0_eq : (box19941_29_gram65_right.bind (run row19941Orientation.signs 30 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130321021532130321063b8215353b1b671b731)) = box19941_29_gram81_run0 := by decide +kernel

private theorem box19941_29_gram81_run : box19941_29_gram65_right.bind (run row19941Orientation.signs 30 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130321021532130321063b8215353b1b671b731) = box19941_29_gram81_run0 :=
  box19941_29_gram81_run0_eq

def box19941_29_gram81 : Tree 12 := .close 30 0x205150315021213032102153536221303210215353622130321021535362213032102153536265322130321021532130321063b8215353b1b671b731
private theorem box19941_29_gram81_checked : box19941_29_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram81_run (by decide +kernel)

def box19941_29_gram65 : Tree 12 := .split 4 0x8173615387b381b3 1 11 (63077555366089) box19941_29_gram66 box19941_29_gram81
theorem box19941_29_gram65_checked : box19941_29_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram65_run box19941_29_gram65_left_eq box19941_29_gram65_right_eq box19941_29_gram66_checked box19941_29_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
