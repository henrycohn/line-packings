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
private theorem box19941_29_gram161_run : box19941_29_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram3_right

private def box19941_29_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram3_right 0 0 4 11 (74327698933506) false).map Grid.toRows)
private def box19941_29_gram161_left : Option (Grid 12) := box19941_29_gram161_leftRows.map Grid.ofRows
private theorem box19941_29_gram161_left_eq : splitChild? row19941Orientation.signs box19941_29_gram3_right 0 0 4 11 (74327698933506) false = box19941_29_gram161_left := by decide +kernel

private def box19941_29_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram3_right 0 0 4 11 (74327698933506) true).map Grid.toRows)
private def box19941_29_gram161_right : Option (Grid 12) := box19941_29_gram161_rightRows.map Grid.ofRows
private theorem box19941_29_gram161_right_eq : splitChild? row19941Orientation.signs box19941_29_gram3_right 0 0 4 11 (74327698933506) true = box19941_29_gram161_right := by decide +kernel

private theorem box19941_29_gram162_run : box19941_29_gram161_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram161_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram161_left

private def box19941_29_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram161_left 0 0 1 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram162_left : Option (Grid 12) := box19941_29_gram162_leftRows.map Grid.ofRows
private theorem box19941_29_gram162_left_eq : splitChild? row19941Orientation.signs box19941_29_gram161_left 0 0 1 11 (96827986068339) false = box19941_29_gram162_left := by decide +kernel

private def box19941_29_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram161_left 0 0 1 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram162_right : Option (Grid 12) := box19941_29_gram162_rightRows.map Grid.ofRows
private theorem box19941_29_gram162_right_eq : splitChild? row19941Orientation.signs box19941_29_gram161_left 0 0 1 11 (96827986068339) true = box19941_29_gram162_right := by decide +kernel

private theorem box19941_29_gram163_run : box19941_29_gram162_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram162_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram162_left

private def box19941_29_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram162_left 0 0 4 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram163_left : Option (Grid 12) := box19941_29_gram163_leftRows.map Grid.ofRows
private theorem box19941_29_gram163_left_eq : splitChild? row19941Orientation.signs box19941_29_gram162_left 0 0 4 11 (51827411798673) false = box19941_29_gram163_left := by decide +kernel

private def box19941_29_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram162_left 0 0 4 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram163_right : Option (Grid 12) := box19941_29_gram163_rightRows.map Grid.ofRows
private theorem box19941_29_gram163_right_eq : splitChild? row19941Orientation.signs box19941_29_gram162_left 0 0 4 11 (51827411798673) true = box19941_29_gram163_right := by decide +kernel

private def box19941_29_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram163_left.bind (run row19941Orientation.signs 4 0xa1b487b381b3b341))).map Grid.toRows)
private def box19941_29_gram164_run0 : Option (Grid 12) := box19941_29_gram164_run0Rows.map Grid.ofRows
private theorem box19941_29_gram164_run0_eq : (box19941_29_gram163_left.bind (run row19941Orientation.signs 4 0xa1b487b381b3b341)) = box19941_29_gram164_run0 := by decide +kernel

private theorem box19941_29_gram164_run : box19941_29_gram163_left.bind (run row19941Orientation.signs 4 0xa1b487b381b3b341) = box19941_29_gram164_run0 :=
  box19941_29_gram164_run0_eq

private def box19941_29_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram164_run0 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram164_left : Option (Grid 12) := box19941_29_gram164_leftRows.map Grid.ofRows
private theorem box19941_29_gram164_left_eq : splitChild? row19941Orientation.signs box19941_29_gram164_run0 0 0 1 11 (85577842500922) false = box19941_29_gram164_left := by decide +kernel

private def box19941_29_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram164_run0 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram164_right : Option (Grid 12) := box19941_29_gram164_rightRows.map Grid.ofRows
private theorem box19941_29_gram164_right_eq : splitChild? row19941Orientation.signs box19941_29_gram164_run0 0 0 1 11 (85577842500922) true = box19941_29_gram164_right := by decide +kernel

private def box19941_29_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram164_left.bind (run row19941Orientation.signs 11 0xa34143ba65b2b65243b17081b671b251b341b731b031))).map Grid.toRows)
private def box19941_29_gram165_run0 : Option (Grid 12) := box19941_29_gram165_run0Rows.map Grid.ofRows
private theorem box19941_29_gram165_run0_eq : (box19941_29_gram164_left.bind (run row19941Orientation.signs 11 0xa34143ba65b2b65243b17081b671b251b341b731b031)) = box19941_29_gram165_run0 := by decide +kernel

private theorem box19941_29_gram165_run : box19941_29_gram164_left.bind (run row19941Orientation.signs 11 0xa34143ba65b2b65243b17081b671b251b341b731b031) = box19941_29_gram165_run0 :=
  box19941_29_gram165_run0_eq

private def box19941_29_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram165_run0 0 0 4 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram165_left : Option (Grid 12) := box19941_29_gram165_leftRows.map Grid.ofRows
private theorem box19941_29_gram165_left_eq : splitChild? row19941Orientation.signs box19941_29_gram165_run0 0 0 4 11 (40577268231256) false = box19941_29_gram165_left := by decide +kernel

private def box19941_29_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram165_run0 0 0 4 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram165_right : Option (Grid 12) := box19941_29_gram165_rightRows.map Grid.ofRows
private theorem box19941_29_gram165_right_eq : splitChild? row19941Orientation.signs box19941_29_gram165_run0 0 0 4 11 (40577268231256) true = box19941_29_gram165_right := by decide +kernel

private def box19941_29_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram165_left.bind (run row19941Orientation.signs 23 0x53626532534132a043ba63b863a7a253a243a043b341a3415341a531a031403143ba42b5a5b4a1b454b143b1b341))).map Grid.toRows)
private def box19941_29_gram166_run0 : Option (Grid 12) := box19941_29_gram166_run0Rows.map Grid.ofRows
private theorem box19941_29_gram166_run0_eq : (box19941_29_gram165_left.bind (run row19941Orientation.signs 23 0x53626532534132a043ba63b863a7a253a243a043b341a3415341a531a031403143ba42b5a5b4a1b454b143b1b341)) = box19941_29_gram166_run0 := by decide +kernel

private theorem box19941_29_gram166_run : box19941_29_gram165_left.bind (run row19941Orientation.signs 23 0x53626532534132a043ba63b863a7a253a243a043b341a3415341a531a031403143ba42b5a5b4a1b454b143b1b341) = box19941_29_gram166_run0 :=
  box19941_29_gram166_run0_eq

def box19941_29_gram166 : Tree 12 := .close 23 0x53626532534132a043ba63b863a7a253a243a043b341a3415341a531a031403143ba42b5a5b4a1b454b143b1b341
private theorem box19941_29_gram166_checked : box19941_29_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram165_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram166_run (by decide +kernel)

private def box19941_29_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram165_right.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051b341403184b064b0a63063206120321043baa0b460b4a8b387b381b380a3b0736052653250b1a051b341a341403164b043ba63b8a5b4a1b4a8b3b07354b1b341))).map Grid.toRows)
private def box19941_29_gram167_run0 : Option (Grid 12) := box19941_29_gram167_run0Rows.map Grid.ofRows
private theorem box19941_29_gram167_run0_eq : (box19941_29_gram165_right.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051b341403184b064b0a63063206120321043baa0b460b4a8b387b381b380a3b0736052653250b1a051b341a341403164b043ba63b8a5b4a1b4a8b3b07354b1b341)) = box19941_29_gram167_run0 := by decide +kernel

private def box19941_29_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram167_run0.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051))).map Grid.toRows)
private def box19941_29_gram167_run32 : Option (Grid 12) := box19941_29_gram167_run32Rows.map Grid.ofRows
private theorem box19941_29_gram167_run32_eq : (box19941_29_gram167_run0.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051)) = box19941_29_gram167_run32 := by decide +kernel

private def box19941_29_gram167_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram167_run32.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153))).map Grid.toRows)
private def box19941_29_gram167_run64 : Option (Grid 12) := box19941_29_gram167_run64Rows.map Grid.ofRows
private theorem box19941_29_gram167_run64_eq : (box19941_29_gram167_run32.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153)) = box19941_29_gram167_run64 := by decide +kernel

private def box19941_29_gram167_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram167_run64.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a37183))).map Grid.toRows)
private def box19941_29_gram167_run96 : Option (Grid 12) := box19941_29_gram167_run96Rows.map Grid.ofRows
private theorem box19941_29_gram167_run96_eq : (box19941_29_gram167_run64.bind (run row19941Orientation.signs 32 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a37183)) = box19941_29_gram167_run96 := by decide +kernel

private def box19941_29_gram167_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram167_run96.bind (run row19941Orientation.signs 4 0x4098809490629231))).map Grid.toRows)
private def box19941_29_gram167_run128 : Option (Grid 12) := box19941_29_gram167_run128Rows.map Grid.ofRows
private theorem box19941_29_gram167_run128_eq : (box19941_29_gram167_run96.bind (run row19941Orientation.signs 4 0x4098809490629231)) = box19941_29_gram167_run128 := by decide +kernel

private theorem box19941_29_gram167_run : box19941_29_gram165_right.bind (run row19941Orientation.signs 132 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051b341403184b064b0a63063206120321043baa0b460b4a8b387b381b380a3b0736052653250b1a051b341a341403164b043ba63b8a5b4a1b4a8b3b07354b1b341) = box19941_29_gram167_run128 :=
  run_from_eq row19941Orientation.signs 32 100 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051b341403184b064b0a63063206120321043baa0b460b4a8b387b381b380a3b0736052653250b1a051b341a341403164b043ba63b8a5b4a1b4a8b3b07354b1b341 box19941_29_gram167_run0_eq (run_from_eq row19941Orientation.signs 32 68 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051 box19941_29_gram167_run32_eq (run_from_eq row19941Orientation.signs 32 36 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153 box19941_29_gram167_run64_eq (run_from_eq row19941Orientation.signs 32 4 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a37183 box19941_29_gram167_run96_eq (box19941_29_gram167_run128_eq))))

def box19941_29_gram167 : Tree 12 := .close 132 0x4098809490629231321093b891b4b980b9402153906292b1403184b0b980b26560b49062605292b150b1b67164b0b980b940213061203210b6a79076b26560b49184908480a371838173b07321536052653250b19781b671b251a051b34184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b370b380a371838173b0732153605250b1b671a051b34153419041403184b064b0a630213063206120321043bab6a7a0b460b49184a8b387b381b380a371838173b0732153605250b1b671a051b341403184b064b0a63063206120321043baa0b460b4a8b387b381b380a3b0736052653250b1a051b341a341403164b043ba63b8a5b4a1b4a8b3b07354b1b341
private theorem box19941_29_gram167_checked : box19941_29_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram165_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram167_run (by decide +kernel)

def box19941_29_gram165 : Tree 12 := .split 11 0xa34143ba65b2b65243b17081b671b251b341b731b031 4 11 (40577268231256) box19941_29_gram166 box19941_29_gram167
private theorem box19941_29_gram165_checked : box19941_29_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram164_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram165_run box19941_29_gram165_left_eq box19941_29_gram165_right_eq box19941_29_gram166_checked box19941_29_gram167_checked

private def box19941_29_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram164_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram168_run0 : Option (Grid 12) := box19941_29_gram168_run0Rows.map Grid.ofRows
private theorem box19941_29_gram168_run0_eq : (box19941_29_gram164_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram168_run0 := by decide +kernel

private theorem box19941_29_gram168_run : box19941_29_gram164_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram168_run0 :=
  box19941_29_gram168_run0_eq

def box19941_29_gram168 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram168_checked : box19941_29_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram164_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram168_run (by decide +kernel)

def box19941_29_gram164 : Tree 12 := .split 4 0xa1b487b381b3b341 1 11 (85577842500922) box19941_29_gram165 box19941_29_gram168
private theorem box19941_29_gram164_checked : box19941_29_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram163_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram164_run box19941_29_gram164_left_eq box19941_29_gram164_right_eq box19941_29_gram165_checked box19941_29_gram168_checked

private def box19941_29_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram163_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341))).map Grid.toRows)
private def box19941_29_gram169_run0 : Option (Grid 12) := box19941_29_gram169_run0Rows.map Grid.ofRows
private theorem box19941_29_gram169_run0_eq : (box19941_29_gram163_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341)) = box19941_29_gram169_run0 := by decide +kernel

private theorem box19941_29_gram169_run : box19941_29_gram163_right.bind (run row19941Orientation.signs 4 0x708187b381b3b341) = box19941_29_gram169_run0 :=
  box19941_29_gram169_run0_eq

private def box19941_29_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram169_run0 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram169_left : Option (Grid 12) := box19941_29_gram169_leftRows.map Grid.ofRows
private theorem box19941_29_gram169_left_eq : splitChild? row19941Orientation.signs box19941_29_gram169_run0 0 0 1 11 (85577842500922) false = box19941_29_gram169_left := by decide +kernel

private def box19941_29_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram169_run0 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram169_right : Option (Grid 12) := box19941_29_gram169_rightRows.map Grid.ofRows
private theorem box19941_29_gram169_right_eq : splitChild? row19941Orientation.signs box19941_29_gram169_run0 0 0 1 11 (85577842500922) true = box19941_29_gram169_right := by decide +kernel

private def box19941_29_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram169_left.bind (run row19941Orientation.signs 13 0xb073605250b1b341b07343b174ba65b2b652b671b251b731b031))).map Grid.toRows)
private def box19941_29_gram170_run0 : Option (Grid 12) := box19941_29_gram170_run0Rows.map Grid.ofRows
private theorem box19941_29_gram170_run0_eq : (box19941_29_gram169_left.bind (run row19941Orientation.signs 13 0xb073605250b1b341b07343b174ba65b2b652b671b251b731b031)) = box19941_29_gram170_run0 := by decide +kernel

private theorem box19941_29_gram170_run : box19941_29_gram169_left.bind (run row19941Orientation.signs 13 0xb073605250b1b341b07343b174ba65b2b652b671b251b731b031) = box19941_29_gram170_run0 :=
  box19941_29_gram170_run0_eq

private def box19941_29_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram170_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
private def box19941_29_gram170_left : Option (Grid 12) := box19941_29_gram170_leftRows.map Grid.ofRows
private theorem box19941_29_gram170_left_eq : splitChild? row19941Orientation.signs box19941_29_gram170_run0 0 0 4 11 (63077555366089) false = box19941_29_gram170_left := by decide +kernel

private def box19941_29_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram170_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
private def box19941_29_gram170_right : Option (Grid 12) := box19941_29_gram170_rightRows.map Grid.ofRows
private theorem box19941_29_gram170_right_eq : splitChild? row19941Orientation.signs box19941_29_gram170_run0 0 0 4 11 (63077555366089) true = box19941_29_gram170_right := by decide +kernel

private def box19941_29_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram170_left.bind (run row19941Orientation.signs 32 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051a6306320a0b460b487b381b370b38173b0736052653250b140b1b671a051b341a34164b06320612043bab073b34143ba71baa5b4a1b470b354b143b140b1b341))).map Grid.toRows)
private def box19941_29_gram171_run0 : Option (Grid 12) := box19941_29_gram171_run0Rows.map Grid.ofRows
private theorem box19941_29_gram171_run0_eq : (box19941_29_gram170_left.bind (run row19941Orientation.signs 32 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051a6306320a0b460b487b381b370b38173b0736052653250b140b1b671a051b341a34164b06320612043bab073b34143ba71baa5b4a1b470b354b143b140b1b341)) = box19941_29_gram171_run0 := by decide +kernel

private def box19941_29_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram171_run0.bind (run row19941Orientation.signs 30 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051))).map Grid.toRows)
private def box19941_29_gram171_run32 : Option (Grid 12) := box19941_29_gram171_run32Rows.map Grid.ofRows
private theorem box19941_29_gram171_run32_eq : (box19941_29_gram171_run0.bind (run row19941Orientation.signs 30 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051)) = box19941_29_gram171_run32 := by decide +kernel

private theorem box19941_29_gram171_run : box19941_29_gram170_left.bind (run row19941Orientation.signs 62 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051a6306320a0b460b487b381b370b38173b0736052653250b140b1b671a051b341a34164b06320612043bab073b34143ba71baa5b4a1b470b354b143b140b1b341) = box19941_29_gram171_run32 :=
  run_from_eq row19941Orientation.signs 32 30 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051a6306320a0b460b487b381b370b38173b0736052653250b140b1b671a051b341a34164b06320612043bab073b34143ba71baa5b4a1b470b354b143b140b1b341 box19941_29_gram171_run0_eq (box19941_29_gram171_run32_eq)

private def box19941_29_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram171_run32 0 0 1 11 (79952770717214) false).map Grid.toRows)
private def box19941_29_gram171_left : Option (Grid 12) := box19941_29_gram171_leftRows.map Grid.ofRows
private theorem box19941_29_gram171_left_eq : splitChild? row19941Orientation.signs box19941_29_gram171_run32 0 0 1 11 (79952770717214) false = box19941_29_gram171_left := by decide +kernel

private def box19941_29_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram171_run32 0 0 1 11 (79952770717214) true).map Grid.toRows)
private def box19941_29_gram171_right : Option (Grid 12) := box19941_29_gram171_rightRows.map Grid.ofRows
private theorem box19941_29_gram171_right_eq : splitChild? row19941Orientation.signs box19941_29_gram171_run32 0 0 1 11 (79952770717214) true = box19941_29_gram171_right := by decide +kernel

private def box19941_29_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram171_left.bind (run row19941Orientation.signs 32 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b487b3b07380736052a5b143b150b140b1b671b341703164b0a6306320612071bab6a7a1b460b487b3b073605264b143b150b140b1b671b251b341b731b031a630))).map Grid.toRows)
private def box19941_29_gram172_run0 : Option (Grid 12) := box19941_29_gram172_run0Rows.map Grid.ofRows
private theorem box19941_29_gram172_run0_eq : (box19941_29_gram171_left.bind (run row19941Orientation.signs 32 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b487b3b07380736052a5b143b150b140b1b671b341703164b0a6306320612071bab6a7a1b460b487b3b073605264b143b150b140b1b671b251b341b731b031a630)) = box19941_29_gram172_run0 := by decide +kernel

private def box19941_29_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram172_run0.bind (run row19941Orientation.signs 32 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b4))).map Grid.toRows)
private def box19941_29_gram172_run32 : Option (Grid 12) := box19941_29_gram172_run32Rows.map Grid.ofRows
private theorem box19941_29_gram172_run32_eq : (box19941_29_gram172_run0.bind (run row19941Orientation.signs 32 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b4)) = box19941_29_gram172_run32 := by decide +kernel

private def box19941_29_gram172_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram172_run32.bind (run row19941Orientation.signs 32 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184))).map Grid.toRows)
private def box19941_29_gram172_run64 : Option (Grid 12) := box19941_29_gram172_run64Rows.map Grid.ofRows
private theorem box19941_29_gram172_run64_eq : (box19941_29_gram172_run32.bind (run row19941Orientation.signs 32 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184)) = box19941_29_gram172_run64 := by decide +kernel

private def box19941_29_gram172_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram172_run64.bind (run row19941Orientation.signs 14 0xb384439184909130931093b891b491a49084906292b18490b980b940))).map Grid.toRows)
private def box19941_29_gram172_run96 : Option (Grid 12) := box19941_29_gram172_run96Rows.map Grid.ofRows
private theorem box19941_29_gram172_run96_eq : (box19941_29_gram172_run64.bind (run row19941Orientation.signs 14 0xb384439184909130931093b891b491a49084906292b18490b980b940)) = box19941_29_gram172_run96 := by decide +kernel

private theorem box19941_29_gram172_run : box19941_29_gram171_left.bind (run row19941Orientation.signs 110 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b487b3b07380736052a5b143b150b140b1b671b341703164b0a6306320612071bab6a7a1b460b487b3b073605264b143b150b140b1b671b251b341b731b031a630) = box19941_29_gram172_run96 :=
  run_from_eq row19941Orientation.signs 32 78 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b487b3b07380736052a5b143b150b140b1b671b341703164b0a6306320612071bab6a7a1b460b487b3b073605264b143b150b140b1b671b251b341b731b031a630 box19941_29_gram172_run0_eq (run_from_eq row19941Orientation.signs 32 46 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b4 box19941_29_gram172_run32_eq (run_from_eq row19941Orientation.signs 32 14 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184 box19941_29_gram172_run64_eq (box19941_29_gram172_run96_eq)))

def box19941_29_gram172 : Tree 12 := .close 110 0xb384439184909130931093b891b491a49084906292b18490b980b940a940b26560b49062653263b192b1b671b9806180b940b26560b4869491849062653264b163b192b1b671a05184b0b9806180b9409076b26561b460b486949184908480736052653264b163b150b19781b671904184b0618061b460b48694918487b381b38173b0738073605264b150b140b1b671b34184b06120b6a761b460b487b3b07380736052a5b143b150b140b1b671b341703164b0a6306320612071bab6a7a1b460b487b3b073605264b143b150b140b1b671b251b341b731b031a630
private theorem box19941_29_gram172_checked : box19941_29_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram172_run (by decide +kernel)

private def box19941_29_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram171_right.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1b981403184b0b9802130321043ba90879076b26560b49184b97487b381b380b370b3b0732153605253b143b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_29_gram173_run0 : Option (Grid 12) := box19941_29_gram173_run0Rows.map Grid.ofRows
private theorem box19941_29_gram173_run0_eq : (box19941_29_gram171_right.bind (run row19941Orientation.signs 32 0x809480739062605292b150b1b981403184b0b9802130321043ba90879076b26560b49184b97487b381b380b370b3b0732153605253b143b150b140b1b671b341b731b031)) = box19941_29_gram173_run0 := by decide +kernel

private def box19941_29_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram173_run0.bind (run row19941Orientation.signs 2 0x80948073))).map Grid.toRows)
private def box19941_29_gram173_run32 : Option (Grid 12) := box19941_29_gram173_run32Rows.map Grid.ofRows
private theorem box19941_29_gram173_run32_eq : (box19941_29_gram173_run0.bind (run row19941Orientation.signs 2 0x80948073)) = box19941_29_gram173_run32 := by decide +kernel

private theorem box19941_29_gram173_run : box19941_29_gram171_right.bind (run row19941Orientation.signs 34 0x809480739062605292b150b1b981403184b0b9802130321043ba90879076b26560b49184b97487b381b380b370b3b0732153605253b143b150b140b1b671b341b731b031) = box19941_29_gram173_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x809480739062605292b150b1b981403184b0b9802130321043ba90879076b26560b49184b97487b381b380b370b3b0732153605253b143b150b140b1b671b341b731b031 box19941_29_gram173_run0_eq (box19941_29_gram173_run32_eq)

def box19941_29_gram173 : Tree 12 := .close 34 0x809480739062605292b150b1b981403184b0b9802130321043ba90879076b26560b49184b97487b381b380b370b3b0732153605253b143b150b140b1b671b341b731b031
private theorem box19941_29_gram173_checked : box19941_29_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram171_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram173_run (by decide +kernel)

def box19941_29_gram171 : Tree 12 := .split 62 0xb6a760b464b1b671a6306120b6a760b4a630b6a760b4a630b6a760b49781b67184b0a63063206120b6a760b491848073605250b184b0a630b6a7a051a6306320a0b460b487b381b370b38173b0736052653250b140b1b671a051b341a34164b06320612043bab073b34143ba71baa5b4a1b470b354b143b140b1b341 1 11 (79952770717214) box19941_29_gram172 box19941_29_gram173
private theorem box19941_29_gram171_checked : box19941_29_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram170_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram171_run box19941_29_gram171_left_eq box19941_29_gram171_right_eq box19941_29_gram172_checked box19941_29_gram173_checked

private def box19941_29_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram170_right.bind (run row19941Orientation.signs 12 0x64b0b6a7a67464b0b974b6717031612074ba71baa1b440b1))).map Grid.toRows)
private def box19941_29_gram174_run0 : Option (Grid 12) := box19941_29_gram174_run0Rows.map Grid.ofRows
private theorem box19941_29_gram174_run0_eq : (box19941_29_gram170_right.bind (run row19941Orientation.signs 12 0x64b0b6a7a67464b0b974b6717031612074ba71baa1b440b1)) = box19941_29_gram174_run0 := by decide +kernel

private theorem box19941_29_gram174_run : box19941_29_gram170_right.bind (run row19941Orientation.signs 12 0x64b0b6a7a67464b0b974b6717031612074ba71baa1b440b1) = box19941_29_gram174_run0 :=
  box19941_29_gram174_run0_eq

private def box19941_29_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram174_run0 0 0 3 11 (-126963295774237) false).map Grid.toRows)
private def box19941_29_gram174_left : Option (Grid 12) := box19941_29_gram174_leftRows.map Grid.ofRows
private theorem box19941_29_gram174_left_eq : splitChild? row19941Orientation.signs box19941_29_gram174_run0 0 0 3 11 (-126963295774237) false = box19941_29_gram174_left := by decide +kernel

private def box19941_29_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram174_run0 0 0 3 11 (-126963295774237) true).map Grid.toRows)
private def box19941_29_gram174_right : Option (Grid 12) := box19941_29_gram174_rightRows.map Grid.ofRows
private theorem box19941_29_gram174_right_eq : splitChild? row19941Orientation.signs box19941_29_gram174_run0 0 0 3 11 (-126963295774237) true = box19941_29_gram174_right := by decide +kernel

private def box19941_29_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram174_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram175_run0 : Option (Grid 12) := box19941_29_gram175_run0Rows.map Grid.ofRows
private theorem box19941_29_gram175_run0_eq : (box19941_29_gram174_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram175_run0 := by decide +kernel

private theorem box19941_29_gram175_run : box19941_29_gram174_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram175_run0 :=
  box19941_29_gram175_run0_eq

def box19941_29_gram175 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram175_checked : box19941_29_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram175_run (by decide +kernel)

private def box19941_29_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram174_right.bind (run row19941Orientation.signs 32 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b1908197619041b26561b460b4917465329781b67163706120b6a760b49184a674b67184b064b06120b6a7a674817380736052653250b140b1637060b487b381b3b073))).map Grid.toRows)
private def box19941_29_gram176_run0 : Option (Grid 12) := box19941_29_gram176_run0Rows.map Grid.ofRows
private theorem box19941_29_gram176_run0_eq : (box19941_29_gram174_right.bind (run row19941Orientation.signs 32 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b1908197619041b26561b460b4917465329781b67163706120b6a760b49184a674b67184b064b06120b6a7a674817380736052653250b140b1637060b487b381b3b073)) = box19941_29_gram176_run0 := by decide +kernel

private def box19941_29_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram176_run0.bind (run row19941Orientation.signs 24 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b19081))).map Grid.toRows)
private def box19941_29_gram176_run32 : Option (Grid 12) := box19941_29_gram176_run32Rows.map Grid.ofRows
private theorem box19941_29_gram176_run32_eq : (box19941_29_gram176_run0.bind (run row19941Orientation.signs 24 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b19081)) = box19941_29_gram176_run32 := by decide +kernel

private theorem box19941_29_gram176_run : box19941_29_gram174_right.bind (run row19941Orientation.signs 56 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b1908197619041b26561b460b4917465329781b67163706120b6a760b49184a674b67184b064b06120b6a7a674817380736052653250b140b1637060b487b381b3b073) = box19941_29_gram176_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b1908197619041b26561b460b4917465329781b67163706120b6a760b49184a674b67184b064b06120b6a7a674817380736052653250b140b1637060b487b381b3b073 box19941_29_gram176_run0_eq (box19941_29_gram176_run32_eq)

def box19941_29_gram176 : Tree 12 := .close 56 0x9130931093b891b49084906292b18490b9809180b940609491749074906292b19761b980b94061209174906292b1908197619041b26561b460b4917465329781b67163706120b6a760b49184a674b67184b064b06120b6a7a674817380736052653250b140b1637060b487b381b3b073
private theorem box19941_29_gram176_checked : box19941_29_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram176_run (by decide +kernel)

def box19941_29_gram174 : Tree 12 := .split 12 0x64b0b6a7a67464b0b974b6717031612074ba71baa1b440b1 3 11 (-126963295774237) box19941_29_gram175 box19941_29_gram176
private theorem box19941_29_gram174_checked : box19941_29_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram170_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram174_run box19941_29_gram174_left_eq box19941_29_gram174_right_eq box19941_29_gram175_checked box19941_29_gram176_checked

def box19941_29_gram170 : Tree 12 := .split 13 0xb073605250b1b341b07343b174ba65b2b652b671b251b731b031 4 11 (63077555366089) box19941_29_gram171 box19941_29_gram174
private theorem box19941_29_gram170_checked : box19941_29_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram170_run box19941_29_gram170_left_eq box19941_29_gram170_right_eq box19941_29_gram171_checked box19941_29_gram174_checked

private def box19941_29_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram169_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram177_run0 : Option (Grid 12) := box19941_29_gram177_run0Rows.map Grid.ofRows
private theorem box19941_29_gram177_run0_eq : (box19941_29_gram169_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram177_run0 := by decide +kernel

private theorem box19941_29_gram177_run : box19941_29_gram169_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram177_run0 :=
  box19941_29_gram177_run0_eq

def box19941_29_gram177 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram177_checked : box19941_29_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram177_run (by decide +kernel)

def box19941_29_gram169 : Tree 12 := .split 4 0x708187b381b3b341 1 11 (85577842500922) box19941_29_gram170 box19941_29_gram177
private theorem box19941_29_gram169_checked : box19941_29_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram163_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram169_run box19941_29_gram169_left_eq box19941_29_gram169_right_eq box19941_29_gram170_checked box19941_29_gram177_checked

def box19941_29_gram163 : Tree 12 := .split 0 0x0 4 11 (51827411798673) box19941_29_gram164 box19941_29_gram169
private theorem box19941_29_gram163_checked : box19941_29_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram162_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram163_run box19941_29_gram163_left_eq box19941_29_gram163_right_eq box19941_29_gram164_checked box19941_29_gram169_checked

private def box19941_29_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram162_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram178_run0 : Option (Grid 12) := box19941_29_gram178_run0Rows.map Grid.ofRows
private theorem box19941_29_gram178_run0_eq : (box19941_29_gram162_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram178_run0 := by decide +kernel

private theorem box19941_29_gram178_run : box19941_29_gram162_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram178_run0 :=
  box19941_29_gram178_run0_eq

def box19941_29_gram178 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram178_checked : box19941_29_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram178_run (by decide +kernel)

def box19941_29_gram162 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram163 box19941_29_gram178
private theorem box19941_29_gram162_checked : box19941_29_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram162_run box19941_29_gram162_left_eq box19941_29_gram162_right_eq box19941_29_gram163_checked box19941_29_gram178_checked

private theorem box19941_29_gram179_run : box19941_29_gram161_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram161_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram161_right

private def box19941_29_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram161_right 0 0 3 11 (-147114831507913) false).map Grid.toRows)
private def box19941_29_gram179_left : Option (Grid 12) := box19941_29_gram179_leftRows.map Grid.ofRows
private theorem box19941_29_gram179_left_eq : splitChild? row19941Orientation.signs box19941_29_gram161_right 0 0 3 11 (-147114831507913) false = box19941_29_gram179_left := by decide +kernel

private def box19941_29_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram161_right 0 0 3 11 (-147114831507913) true).map Grid.toRows)
private def box19941_29_gram179_right : Option (Grid 12) := box19941_29_gram179_rightRows.map Grid.ofRows
private theorem box19941_29_gram179_right_eq : splitChild? row19941Orientation.signs box19941_29_gram161_right 0 0 3 11 (-147114831507913) true = box19941_29_gram179_right := by decide +kernel

private def box19941_29_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram179_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram180_run0 : Option (Grid 12) := box19941_29_gram180_run0Rows.map Grid.ofRows
private theorem box19941_29_gram180_run0_eq : (box19941_29_gram179_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram180_run0 := by decide +kernel

private theorem box19941_29_gram180_run : box19941_29_gram179_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram180_run0 :=
  box19941_29_gram180_run0_eq

def box19941_29_gram180 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram180_checked : box19941_29_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram179_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram180_run (by decide +kernel)

private theorem box19941_29_gram181_run : box19941_29_gram179_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram179_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram179_right

private def box19941_29_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram179_right 0 0 1 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram181_left : Option (Grid 12) := box19941_29_gram181_leftRows.map Grid.ofRows
private theorem box19941_29_gram181_left_eq : splitChild? row19941Orientation.signs box19941_29_gram179_right 0 0 1 11 (96827986068339) false = box19941_29_gram181_left := by decide +kernel

private def box19941_29_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram179_right 0 0 1 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram181_right : Option (Grid 12) := box19941_29_gram181_rightRows.map Grid.ofRows
private theorem box19941_29_gram181_right_eq : splitChild? row19941Orientation.signs box19941_29_gram179_right 0 0 1 11 (96827986068339) true = box19941_29_gram181_right := by decide +kernel

private def box19941_29_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram181_left.bind (run row19941Orientation.signs 3 0x74bab731b031))).map Grid.toRows)
private def box19941_29_gram182_run0 : Option (Grid 12) := box19941_29_gram182_run0Rows.map Grid.ofRows
private theorem box19941_29_gram182_run0_eq : (box19941_29_gram181_left.bind (run row19941Orientation.signs 3 0x74bab731b031)) = box19941_29_gram182_run0 := by decide +kernel

private theorem box19941_29_gram182_run : box19941_29_gram181_left.bind (run row19941Orientation.signs 3 0x74bab731b031) = box19941_29_gram182_run0 :=
  box19941_29_gram182_run0_eq

private def box19941_29_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram182_run0 0 0 4 11 (96827986068339) false).map Grid.toRows)
private def box19941_29_gram182_left : Option (Grid 12) := box19941_29_gram182_leftRows.map Grid.ofRows
private theorem box19941_29_gram182_left_eq : splitChild? row19941Orientation.signs box19941_29_gram182_run0 0 0 4 11 (96827986068339) false = box19941_29_gram182_left := by decide +kernel

private def box19941_29_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram182_run0 0 0 4 11 (96827986068339) true).map Grid.toRows)
private def box19941_29_gram182_right : Option (Grid 12) := box19941_29_gram182_rightRows.map Grid.ofRows
private theorem box19941_29_gram182_right_eq : splitChild? row19941Orientation.signs box19941_29_gram182_run0 0 0 4 11 (96827986068339) true = box19941_29_gram182_right := by decide +kernel

private def box19941_29_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram182_left.bind (run row19941Orientation.signs 4 0x657171baa1b470b4))).map Grid.toRows)
private def box19941_29_gram183_run0 : Option (Grid 12) := box19941_29_gram183_run0Rows.map Grid.ofRows
private theorem box19941_29_gram183_run0_eq : (box19941_29_gram182_left.bind (run row19941Orientation.signs 4 0x657171baa1b470b4)) = box19941_29_gram183_run0 := by decide +kernel

private theorem box19941_29_gram183_run : box19941_29_gram182_left.bind (run row19941Orientation.signs 4 0x657171baa1b470b4) = box19941_29_gram183_run0 :=
  box19941_29_gram183_run0_eq

private def box19941_29_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram183_run0 0 0 3 11 (-133221552355543) false).map Grid.toRows)
private def box19941_29_gram183_left : Option (Grid 12) := box19941_29_gram183_leftRows.map Grid.ofRows
private theorem box19941_29_gram183_left_eq : splitChild? row19941Orientation.signs box19941_29_gram183_run0 0 0 3 11 (-133221552355543) false = box19941_29_gram183_left := by decide +kernel

private def box19941_29_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram183_run0 0 0 3 11 (-133221552355543) true).map Grid.toRows)
private def box19941_29_gram183_right : Option (Grid 12) := box19941_29_gram183_rightRows.map Grid.ofRows
private theorem box19941_29_gram183_right_eq : splitChild? row19941Orientation.signs box19941_29_gram183_run0 0 0 3 11 (-133221552355543) true = box19941_29_gram183_right := by decide +kernel

private def box19941_29_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram183_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram184_run0 : Option (Grid 12) := box19941_29_gram184_run0Rows.map Grid.ofRows
private theorem box19941_29_gram184_run0_eq : (box19941_29_gram183_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram184_run0 := by decide +kernel

private theorem box19941_29_gram184_run : box19941_29_gram183_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram184_run0 :=
  box19941_29_gram184_run0_eq

def box19941_29_gram184 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram184_checked : box19941_29_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram183_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram184_run (by decide +kernel)

private def box19941_29_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram183_right.bind (run row19941Orientation.signs 10 0xb6a7a67464b161536152653263b8b67181b3b073))).map Grid.toRows)
private def box19941_29_gram185_run0 : Option (Grid 12) := box19941_29_gram185_run0Rows.map Grid.ofRows
private theorem box19941_29_gram185_run0_eq : (box19941_29_gram183_right.bind (run row19941Orientation.signs 10 0xb6a7a67464b161536152653263b8b67181b3b073)) = box19941_29_gram185_run0 := by decide +kernel

private theorem box19941_29_gram185_run : box19941_29_gram183_right.bind (run row19941Orientation.signs 10 0xb6a7a67464b161536152653263b8b67181b3b073) = box19941_29_gram185_run0 :=
  box19941_29_gram185_run0_eq

private def box19941_29_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram185_run0 0 0 1 11 (85577842500922) false).map Grid.toRows)
private def box19941_29_gram185_left : Option (Grid 12) := box19941_29_gram185_leftRows.map Grid.ofRows
private theorem box19941_29_gram185_left_eq : splitChild? row19941Orientation.signs box19941_29_gram185_run0 0 0 1 11 (85577842500922) false = box19941_29_gram185_left := by decide +kernel

private def box19941_29_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram185_run0 0 0 1 11 (85577842500922) true).map Grid.toRows)
private def box19941_29_gram185_right : Option (Grid 12) := box19941_29_gram185_rightRows.map Grid.ofRows
private theorem box19941_29_gram185_right_eq : splitChild? row19941Orientation.signs box19941_29_gram185_run0 0 0 1 11 (85577842500922) true = box19941_29_gram185_right := by decide +kernel

private def box19941_29_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram185_left.bind (run row19941Orientation.signs 32 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b74164b07230612074bab6a797b460b491a4a974a67487b38173b671b741703164b0612074ba71bab6a7a1b4a67487b3605264b154b150b140b1b671b251b741b031))).map Grid.toRows)
private def box19941_29_gram186_run0 : Option (Grid 12) := box19941_29_gram186_run0Rows.map Grid.ofRows
private theorem box19941_29_gram186_run0_eq : (box19941_29_gram185_left.bind (run row19941Orientation.signs 32 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b74164b07230612074bab6a797b460b491a4a974a67487b38173b671b741703164b0612074ba71bab6a7a1b4a67487b3605264b154b150b140b1b671b251b741b031)) = box19941_29_gram186_run0 := by decide +kernel

private def box19941_29_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram186_run0.bind (run row19941Orientation.signs 32 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b741))).map Grid.toRows)
private def box19941_29_gram186_run32 : Option (Grid 12) := box19941_29_gram186_run32Rows.map Grid.ofRows
private theorem box19941_29_gram186_run32_eq : (box19941_29_gram186_run0.bind (run row19941Orientation.signs 32 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b741)) = box19941_29_gram186_run32 := by decide +kernel

private def box19941_29_gram186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram186_run32.bind (run row19941Orientation.signs 32 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074ba))).map Grid.toRows)
private def box19941_29_gram186_run64 : Option (Grid 12) := box19941_29_gram186_run64Rows.map Grid.ofRows
private theorem box19941_29_gram186_run64_eq : (box19941_29_gram186_run32.bind (run row19941Orientation.signs 32 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074ba)) = box19941_29_gram186_run64 := by decide +kernel

private def box19941_29_gram186_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram186_run64.bind (run row19941Orientation.signs 9 0x709490626081408192718690849074908190))).map Grid.toRows)
private def box19941_29_gram186_run96 : Option (Grid 12) := box19941_29_gram186_run96Rows.map Grid.ofRows
private theorem box19941_29_gram186_run96_eq : (box19941_29_gram186_run64.bind (run row19941Orientation.signs 9 0x709490626081408192718690849074908190)) = box19941_29_gram186_run96 := by decide +kernel

private theorem box19941_29_gram186_run : box19941_29_gram185_left.bind (run row19941Orientation.signs 105 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b74164b07230612074bab6a797b460b491a4a974a67487b38173b671b741703164b0612074ba71bab6a7a1b4a67487b3605264b154b150b140b1b671b251b741b031) = box19941_29_gram186_run96 :=
  run_from_eq row19941Orientation.signs 32 73 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b74164b07230612074bab6a797b460b491a4a974a67487b38173b671b741703164b0612074ba71bab6a7a1b4a67487b3605264b154b150b140b1b671b251b741b031 box19941_29_gram186_run0_eq (run_from_eq row19941Orientation.signs 32 41 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b741 box19941_29_gram186_run32_eq (run_from_eq row19941Orientation.signs 32 9 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074ba box19941_29_gram186_run64_eq (box19941_29_gram186_run96_eq)))

def box19941_29_gram186 : Tree 12 := .close 105 0x7094906260814081927186908490749081907190619091809740724072302130321074ba4296219661b470946094917490748073906261526532b6919271b7416490b98063709740724021306120321074bab6a7429642b521b5b26560949174907487b380737253906264b192b19081b6719761b7417541904161b074bab6a786a7b26561b460b4b974a6749174b671b74164b07230612074bab6a797b460b491a4a974a67487b38173b671b741703164b0612074ba71bab6a7a1b4a67487b3605264b154b150b140b1b671b251b741b031
private theorem box19941_29_gram186_checked : box19941_29_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram185_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram186_run (by decide +kernel)

private def box19941_29_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram185_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram187_run0 : Option (Grid 12) := box19941_29_gram187_run0Rows.map Grid.ofRows
private theorem box19941_29_gram187_run0_eq : (box19941_29_gram185_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram187_run0 := by decide +kernel

private theorem box19941_29_gram187_run : box19941_29_gram185_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram187_run0 :=
  box19941_29_gram187_run0_eq

def box19941_29_gram187 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram187_checked : box19941_29_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram185_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram187_run (by decide +kernel)

def box19941_29_gram185 : Tree 12 := .split 10 0xb6a7a67464b161536152653263b8b67181b3b073 1 11 (85577842500922) box19941_29_gram186 box19941_29_gram187
private theorem box19941_29_gram185_checked : box19941_29_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram183_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram185_run box19941_29_gram185_left_eq box19941_29_gram185_right_eq box19941_29_gram186_checked box19941_29_gram187_checked

def box19941_29_gram183 : Tree 12 := .split 4 0x657171baa1b470b4 3 11 (-133221552355543) box19941_29_gram184 box19941_29_gram185
private theorem box19941_29_gram183_checked : box19941_29_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram183_run box19941_29_gram183_left_eq box19941_29_gram183_right_eq box19941_29_gram184_checked box19941_29_gram185_checked

private def box19941_29_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram182_right.bind (run row19941Orientation.signs 32 0xa96161b9b6a761a7a9b4a1b4b974a67491746152653264b1b671b471b74174ba63b8b6a7617597b491a4a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741))).map Grid.toRows)
private def box19941_29_gram188_run0 : Option (Grid 12) := box19941_29_gram188_run0Rows.map Grid.ofRows
private theorem box19941_29_gram188_run0_eq : (box19941_29_gram182_right.bind (run row19941Orientation.signs 32 0xa96161b9b6a761a7a9b4a1b4b974a67491746152653264b1b671b471b74174ba63b8b6a7617597b491a4a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741)) = box19941_29_gram188_run0 := by decide +kernel

private def box19941_29_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram188_run0.bind (run row19941Orientation.signs 4 0xa96161b9b6a761a7))).map Grid.toRows)
private def box19941_29_gram188_run32 : Option (Grid 12) := box19941_29_gram188_run32Rows.map Grid.ofRows
private theorem box19941_29_gram188_run32_eq : (box19941_29_gram188_run0.bind (run row19941Orientation.signs 4 0xa96161b9b6a761a7)) = box19941_29_gram188_run32 := by decide +kernel

private theorem box19941_29_gram188_run : box19941_29_gram182_right.bind (run row19941Orientation.signs 36 0xa96161b9b6a761a7a9b4a1b4b974a67491746152653264b1b671b471b74174ba63b8b6a7617597b491a4a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741) = box19941_29_gram188_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xa96161b9b6a761a7a9b4a1b4b974a67491746152653264b1b671b471b74174ba63b8b6a7617597b491a4a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741 box19941_29_gram188_run0_eq (box19941_29_gram188_run32_eq)

def box19941_29_gram188 : Tree 12 := .close 36 0xa96161b9b6a761a7a9b4a1b4b974a67491746152653264b1b671b471b74174ba63b8b6a7617597b491a4a974a67461526532b6716571b741754174ba71ba63b8a1b454b1b671b741
private theorem box19941_29_gram188_checked : box19941_29_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram182_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram188_run (by decide +kernel)

def box19941_29_gram182 : Tree 12 := .split 3 0x74bab731b031 4 11 (96827986068339) box19941_29_gram183 box19941_29_gram188
private theorem box19941_29_gram182_checked : box19941_29_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram182_run box19941_29_gram182_left_eq box19941_29_gram182_right_eq box19941_29_gram183_checked box19941_29_gram188_checked

private def box19941_29_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram181_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_29_gram189_run0 : Option (Grid 12) := box19941_29_gram189_run0Rows.map Grid.ofRows
private theorem box19941_29_gram189_run0_eq : (box19941_29_gram181_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_29_gram189_run0 := by decide +kernel

private theorem box19941_29_gram189_run : box19941_29_gram181_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_29_gram189_run0 :=
  box19941_29_gram189_run0_eq

def box19941_29_gram189 : Tree 12 := .close 1 0xb031
private theorem box19941_29_gram189_checked : box19941_29_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram181_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram189_run (by decide +kernel)

def box19941_29_gram181 : Tree 12 := .split 0 0x0 1 11 (96827986068339) box19941_29_gram182 box19941_29_gram189
private theorem box19941_29_gram181_checked : box19941_29_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram179_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram181_run box19941_29_gram181_left_eq box19941_29_gram181_right_eq box19941_29_gram182_checked box19941_29_gram189_checked

def box19941_29_gram179 : Tree 12 := .split 0 0x0 3 11 (-147114831507913) box19941_29_gram180 box19941_29_gram181
private theorem box19941_29_gram179_checked : box19941_29_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram161_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram179_run box19941_29_gram179_left_eq box19941_29_gram179_right_eq box19941_29_gram180_checked box19941_29_gram181_checked

def box19941_29_gram161 : Tree 12 := .split 0 0x0 4 11 (74327698933506) box19941_29_gram162 box19941_29_gram179
theorem box19941_29_gram161_checked : box19941_29_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram161_run box19941_29_gram161_left_eq box19941_29_gram161_right_eq box19941_29_gram162_checked box19941_29_gram179_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
