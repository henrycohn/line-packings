module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box13.Bounds

/-! # Gram checks for row 27823 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram22_left.bind (run row27823Orientation.signs 1 0x21b5))).map Grid.toRows)
private def box27823_13_gram23_run0 : Option (Grid 12) := box27823_13_gram23_run0Rows.map Grid.ofRows
private theorem box27823_13_gram23_run0_eq : (box27823_13_gram22_left.bind (run row27823Orientation.signs 1 0x21b5)) = box27823_13_gram23_run0 := by decide +kernel

private theorem box27823_13_gram23_run : box27823_13_gram22_left.bind (run row27823Orientation.signs 1 0x21b5) = box27823_13_gram23_run0 :=
  box27823_13_gram23_run0_eq

private def box27823_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram23_run0 0 0 3 11 (-62068892848982) false).map Grid.toRows)
private def box27823_13_gram23_left : Option (Grid 12) := box27823_13_gram23_leftRows.map Grid.ofRows
private theorem box27823_13_gram23_left_eq : splitChild? row27823Orientation.signs box27823_13_gram23_run0 0 0 3 11 (-62068892848982) false = box27823_13_gram23_left := by decide +kernel

private def box27823_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram23_run0 0 0 3 11 (-62068892848982) true).map Grid.toRows)
private def box27823_13_gram23_right : Option (Grid 12) := box27823_13_gram23_rightRows.map Grid.ofRows
private theorem box27823_13_gram23_right_eq : splitChild? row27823Orientation.signs box27823_13_gram23_run0 0 0 3 11 (-62068892848982) true = box27823_13_gram23_right := by decide +kernel

private theorem box27823_13_gram24_run : box27823_13_gram23_left.bind (run row27823Orientation.signs 0 0x0) = box27823_13_gram23_left :=
  run_from_zero row27823Orientation.signs 0 box27823_13_gram23_left

private def box27823_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram23_left 0 0 1 11 (74859022951068) false).map Grid.toRows)
private def box27823_13_gram24_left : Option (Grid 12) := box27823_13_gram24_leftRows.map Grid.ofRows
private theorem box27823_13_gram24_left_eq : splitChild? row27823Orientation.signs box27823_13_gram23_left 0 0 1 11 (74859022951068) false = box27823_13_gram24_left := by decide +kernel

private def box27823_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram23_left 0 0 1 11 (74859022951068) true).map Grid.toRows)
private def box27823_13_gram24_right : Option (Grid 12) := box27823_13_gram24_rightRows.map Grid.ofRows
private theorem box27823_13_gram24_right_eq : splitChild? row27823Orientation.signs box27823_13_gram23_left 0 0 1 11 (74859022951068) true = box27823_13_gram24_right := by decide +kernel

private def box27823_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram24_left.bind (run row27823Orientation.signs 17 0xb251b051502121b03210b051502121b0b251b051502121b0b051502121b5b251b031))).map Grid.toRows)
private def box27823_13_gram25_run0 : Option (Grid 12) := box27823_13_gram25_run0Rows.map Grid.ofRows
private theorem box27823_13_gram25_run0_eq : (box27823_13_gram24_left.bind (run row27823Orientation.signs 17 0xb251b051502121b03210b051502121b0b251b051502121b0b051502121b5b251b031)) = box27823_13_gram25_run0 := by decide +kernel

private theorem box27823_13_gram25_run : box27823_13_gram24_left.bind (run row27823Orientation.signs 17 0xb251b051502121b03210b051502121b0b251b051502121b0b051502121b5b251b031) = box27823_13_gram25_run0 :=
  box27823_13_gram25_run0_eq

private def box27823_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram25_run0 0 0 3 11 (-79262193222309) false).map Grid.toRows)
private def box27823_13_gram25_left : Option (Grid 12) := box27823_13_gram25_leftRows.map Grid.ofRows
private theorem box27823_13_gram25_left_eq : splitChild? row27823Orientation.signs box27823_13_gram25_run0 0 0 3 11 (-79262193222309) false = box27823_13_gram25_left := by decide +kernel

private def box27823_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram25_run0 0 0 3 11 (-79262193222309) true).map Grid.toRows)
private def box27823_13_gram25_right : Option (Grid 12) := box27823_13_gram25_rightRows.map Grid.ofRows
private theorem box27823_13_gram25_right_eq : splitChild? row27823Orientation.signs box27823_13_gram25_run0 0 0 3 11 (-79262193222309) true = box27823_13_gram25_right := by decide +kernel

private def box27823_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram25_left.bind (run row27823Orientation.signs 2 0x73b8b753))).map Grid.toRows)
private def box27823_13_gram26_run0 : Option (Grid 12) := box27823_13_gram26_run0Rows.map Grid.ofRows
private theorem box27823_13_gram26_run0_eq : (box27823_13_gram25_left.bind (run row27823Orientation.signs 2 0x73b8b753)) = box27823_13_gram26_run0 := by decide +kernel

private theorem box27823_13_gram26_run : box27823_13_gram25_left.bind (run row27823Orientation.signs 2 0x73b8b753) = box27823_13_gram26_run0 :=
  box27823_13_gram26_run0_eq

private def box27823_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram26_run0 0 0 1 11 (59603900547403) false).map Grid.toRows)
private def box27823_13_gram26_left : Option (Grid 12) := box27823_13_gram26_leftRows.map Grid.ofRows
private theorem box27823_13_gram26_left_eq : splitChild? row27823Orientation.signs box27823_13_gram26_run0 0 0 1 11 (59603900547403) false = box27823_13_gram26_left := by decide +kernel

private def box27823_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram26_run0 0 0 1 11 (59603900547403) true).map Grid.toRows)
private def box27823_13_gram26_right : Option (Grid 12) := box27823_13_gram26_rightRows.map Grid.ofRows
private theorem box27823_13_gram26_right_eq : splitChild? row27823Orientation.signs box27823_13_gram26_run0 0 0 1 11 (59603900547403) true = box27823_13_gram26_right := by decide +kernel

private def box27823_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram26_left.bind (run row27823Orientation.signs 18 0xb062603232b1b251b051b2316320321063b996b521b565b260b2b15252b132b1b251b231))).map Grid.toRows)
private def box27823_13_gram27_run0 : Option (Grid 12) := box27823_13_gram27_run0Rows.map Grid.ofRows
private theorem box27823_13_gram27_run0_eq : (box27823_13_gram26_left.bind (run row27823Orientation.signs 18 0xb062603232b1b251b051b2316320321063b996b521b565b260b2b15252b132b1b251b231)) = box27823_13_gram27_run0 := by decide +kernel

private theorem box27823_13_gram27_run : box27823_13_gram26_left.bind (run row27823Orientation.signs 18 0xb062603232b1b251b051b2316320321063b996b521b565b260b2b15252b132b1b251b231) = box27823_13_gram27_run0 :=
  box27823_13_gram27_run0_eq

def box27823_13_gram27 : Tree 12 := .close 18 0xb062603232b1b251b051b2316320321063b996b521b565b260b2b15252b132b1b251b231
private theorem box27823_13_gram27_checked : box27823_13_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram27_run (by decide +kernel)

private def box27823_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram26_right.bind (run row27823Orientation.signs 16 0x3210a2b3a37232b1a2b3ba81b25121b0321081b384b1a3b1b051b031502121b0))).map Grid.toRows)
private def box27823_13_gram28_run0 : Option (Grid 12) := box27823_13_gram28_run0Rows.map Grid.ofRows
private theorem box27823_13_gram28_run0_eq : (box27823_13_gram26_right.bind (run row27823Orientation.signs 16 0x3210a2b3a37232b1a2b3ba81b25121b0321081b384b1a3b1b051b031502121b0)) = box27823_13_gram28_run0 := by decide +kernel

private theorem box27823_13_gram28_run : box27823_13_gram26_right.bind (run row27823Orientation.signs 16 0x3210a2b3a37232b1a2b3ba81b25121b0321081b384b1a3b1b051b031502121b0) = box27823_13_gram28_run0 :=
  box27823_13_gram28_run0_eq

private def box27823_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram28_run0 0 0 3 11 (-87858843408972) false).map Grid.toRows)
private def box27823_13_gram28_left : Option (Grid 12) := box27823_13_gram28_leftRows.map Grid.ofRows
private theorem box27823_13_gram28_left_eq : splitChild? row27823Orientation.signs box27823_13_gram28_run0 0 0 3 11 (-87858843408972) false = box27823_13_gram28_left := by decide +kernel

private def box27823_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram28_run0 0 0 3 11 (-87858843408972) true).map Grid.toRows)
private def box27823_13_gram28_right : Option (Grid 12) := box27823_13_gram28_rightRows.map Grid.ofRows
private theorem box27823_13_gram28_right_eq : splitChild? row27823Orientation.signs box27823_13_gram28_run0 0 0 3 11 (-87858843408972) true = box27823_13_gram28_right := by decide +kernel

private def box27823_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram28_left.bind (run row27823Orientation.signs 27 0xa08480a2a062803260b182a1a281a0814031a821a02161a8a1848493819382b1439121b061b8a19498b391b381b380b343b180b1b031))).map Grid.toRows)
private def box27823_13_gram29_run0 : Option (Grid 12) := box27823_13_gram29_run0Rows.map Grid.ofRows
private theorem box27823_13_gram29_run0_eq : (box27823_13_gram28_left.bind (run row27823Orientation.signs 27 0xa08480a2a062803260b182a1a281a0814031a821a02161a8a1848493819382b1439121b061b8a19498b391b381b380b343b180b1b031)) = box27823_13_gram29_run0 := by decide +kernel

private theorem box27823_13_gram29_run : box27823_13_gram28_left.bind (run row27823Orientation.signs 27 0xa08480a2a062803260b182a1a281a0814031a821a02161a8a1848493819382b1439121b061b8a19498b391b381b380b343b180b1b031) = box27823_13_gram29_run0 :=
  box27823_13_gram29_run0_eq

def box27823_13_gram29 : Tree 12 := .close 27 0xa08480a2a062803260b182a1a281a0814031a821a02161a8a1848493819382b1439121b061b8a19498b391b381b380b343b180b1b031
private theorem box27823_13_gram29_checked : box27823_13_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram29_run (by decide +kernel)

private def box27823_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram28_right.bind (run row27823Orientation.signs 32 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a18282b14391ba81a281b251b051923190316321502161b021b063205310b210521063b861b8a19495b382b391b381b3a182a372605253b182b132b150b1b231b031))).map Grid.toRows)
private def box27823_13_gram30_run0 : Option (Grid 12) := box27823_13_gram30_run0Rows.map Grid.ofRows
private theorem box27823_13_gram30_run0_eq : (box27823_13_gram28_right.bind (run row27823Orientation.signs 32 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a18282b14391ba81a281b251b051923190316321502161b021b063205310b210521063b861b8a19495b382b391b381b3a182a372605253b182b132b150b1b231b031)) = box27823_13_gram30_run0 := by decide +kernel

private def box27823_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram30_run0.bind (run row27823Orientation.signs 24 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a182))).map Grid.toRows)
private def box27823_13_gram30_run32 : Option (Grid 12) := box27823_13_gram30_run32Rows.map Grid.ofRows
private theorem box27823_13_gram30_run32_eq : (box27823_13_gram30_run0.bind (run row27823Orientation.signs 24 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a182)) = box27823_13_gram30_run32 := by decide +kernel

private theorem box27823_13_gram30_run : box27823_13_gram28_right.bind (run row27823Orientation.signs 56 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a18282b14391ba81a281b251b051923190316321502161b021b063205310b210521063b861b8a19495b382b391b381b3a182a372605253b182b132b150b1b231b031) = box27823_13_gram30_run32 :=
  run_from_eq row27823Orientation.signs 32 24 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a18282b14391ba81a281b251b051923190316321502161b021b063205310b210521063b861b8a19495b382b391b381b3a182a372605253b182b132b150b1b231b031 box27823_13_gram30_run0_eq (box27823_13_gram30_run32_eq)

def box27823_13_gram30 : Tree 12 := .close 56 0xa18484b3b4a3a193ba83a362a941632161b0b4902130321063b932b992b6a3b4a2b3b4938493965365b2a3b260b2a18282b14391ba81a281b251b051923190316321502161b021b063205310b210521063b861b8a19495b382b391b381b3a182a372605253b182b132b150b1b231b031
private theorem box27823_13_gram30_checked : box27823_13_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram30_run (by decide +kernel)

def box27823_13_gram28 : Tree 12 := .split 16 0x3210a2b3a37232b1a2b3ba81b25121b0321081b384b1a3b1b051b031502121b0 3 11 (-87858843408972) box27823_13_gram29 box27823_13_gram30
private theorem box27823_13_gram28_checked : box27823_13_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram28_run box27823_13_gram28_left_eq box27823_13_gram28_right_eq box27823_13_gram29_checked box27823_13_gram30_checked

def box27823_13_gram26 : Tree 12 := .split 2 0x73b8b753 1 11 (59603900547403) box27823_13_gram27 box27823_13_gram28
private theorem box27823_13_gram26_checked : box27823_13_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram26_run box27823_13_gram26_left_eq box27823_13_gram26_right_eq box27823_13_gram27_checked box27823_13_gram28_checked

private def box27823_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram25_right.bind (run row27823Orientation.signs 25 0x321032b621b6b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b231b031))).map Grid.toRows)
private def box27823_13_gram31_run0 : Option (Grid 12) := box27823_13_gram31_run0Rows.map Grid.ofRows
private theorem box27823_13_gram31_run0_eq : (box27823_13_gram25_right.bind (run row27823Orientation.signs 25 0x321032b621b6b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b231b031)) = box27823_13_gram31_run0 := by decide +kernel

private theorem box27823_13_gram31_run : box27823_13_gram25_right.bind (run row27823Orientation.signs 25 0x321032b621b6b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b231b031) = box27823_13_gram31_run0 :=
  box27823_13_gram31_run0_eq

def box27823_13_gram31 : Tree 12 := .close 25 0x321032b621b6b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b231b031
private theorem box27823_13_gram31_checked : box27823_13_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram31_run (by decide +kernel)

def box27823_13_gram25 : Tree 12 := .split 17 0xb251b051502121b03210b051502121b0b251b051502121b0b051502121b5b251b031 3 11 (-79262193222309) box27823_13_gram26 box27823_13_gram31
private theorem box27823_13_gram25_checked : box27823_13_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram25_run box27823_13_gram25_left_eq box27823_13_gram25_right_eq box27823_13_gram26_checked box27823_13_gram31_checked

private def box27823_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041))).map Grid.toRows)
private def box27823_13_gram32_run0 : Option (Grid 12) := box27823_13_gram32_run0Rows.map Grid.ofRows
private theorem box27823_13_gram32_run0_eq : (box27823_13_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041)) = box27823_13_gram32_run0 := by decide +kernel

private theorem box27823_13_gram32_run : box27823_13_gram24_right.bind (run row27823Orientation.signs 2 0xa1b8b041) = box27823_13_gram32_run0 :=
  box27823_13_gram32_run0_eq

private def box27823_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram32_run0 0 0 3 11 (-79262193222309) false).map Grid.toRows)
private def box27823_13_gram32_left : Option (Grid 12) := box27823_13_gram32_leftRows.map Grid.ofRows
private theorem box27823_13_gram32_left_eq : splitChild? row27823Orientation.signs box27823_13_gram32_run0 0 0 3 11 (-79262193222309) false = box27823_13_gram32_left := by decide +kernel

private def box27823_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram32_run0 0 0 3 11 (-79262193222309) true).map Grid.toRows)
private def box27823_13_gram32_right : Option (Grid 12) := box27823_13_gram32_rightRows.map Grid.ofRows
private theorem box27823_13_gram32_right_eq : splitChild? row27823Orientation.signs box27823_13_gram32_run0 0 0 3 11 (-79262193222309) true = box27823_13_gram32_right := by decide +kernel

private theorem box27823_13_gram33_run : box27823_13_gram32_left.bind (run row27823Orientation.signs 0 0x0) = box27823_13_gram32_left :=
  run_from_zero row27823Orientation.signs 0 box27823_13_gram32_left

private def box27823_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram32_left 0 0 1 11 (90114145354733) false).map Grid.toRows)
private def box27823_13_gram33_left : Option (Grid 12) := box27823_13_gram33_leftRows.map Grid.ofRows
private theorem box27823_13_gram33_left_eq : splitChild? row27823Orientation.signs box27823_13_gram32_left 0 0 1 11 (90114145354733) false = box27823_13_gram33_left := by decide +kernel

private def box27823_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram32_left 0 0 1 11 (90114145354733) true).map Grid.toRows)
private def box27823_13_gram33_right : Option (Grid 12) := box27823_13_gram33_rightRows.map Grid.ofRows
private theorem box27823_13_gram33_right_eq : splitChild? row27823Orientation.signs box27823_13_gram32_left 0 0 1 11 (90114145354733) true = box27823_13_gram33_right := by decide +kernel

private def box27823_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram33_left.bind (run row27823Orientation.signs 3 0x859384b1a3b1))).map Grid.toRows)
private def box27823_13_gram34_run0 : Option (Grid 12) := box27823_13_gram34_run0Rows.map Grid.ofRows
private theorem box27823_13_gram34_run0_eq : (box27823_13_gram33_left.bind (run row27823Orientation.signs 3 0x859384b1a3b1)) = box27823_13_gram34_run0 := by decide +kernel

private theorem box27823_13_gram34_run : box27823_13_gram33_left.bind (run row27823Orientation.signs 3 0x859384b1a3b1) = box27823_13_gram34_run0 :=
  box27823_13_gram34_run0_eq

private def box27823_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram34_run0 0 0 3 11 (-87858843408972) false).map Grid.toRows)
private def box27823_13_gram34_left : Option (Grid 12) := box27823_13_gram34_leftRows.map Grid.ofRows
private theorem box27823_13_gram34_left_eq : splitChild? row27823Orientation.signs box27823_13_gram34_run0 0 0 3 11 (-87858843408972) false = box27823_13_gram34_left := by decide +kernel

private def box27823_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram34_run0 0 0 3 11 (-87858843408972) true).map Grid.toRows)
private def box27823_13_gram34_right : Option (Grid 12) := box27823_13_gram34_rightRows.map Grid.ofRows
private theorem box27823_13_gram34_right_eq : splitChild? row27823Orientation.signs box27823_13_gram34_run0 0 0 3 11 (-87858843408972) true = box27823_13_gram34_right := by decide +kernel

private def box27823_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram34_left.bind (run row27823Orientation.signs 32 0x913090a4a9b3a062a352a5b160b1a281ba2061a8a394a194a094a372a06282b160b182a1ba81a981a281321061a8a18484938193903121b073b861b898b391b3b753b25353b143b1b031))).map Grid.toRows)
private def box27823_13_gram35_run0 : Option (Grid 12) := box27823_13_gram35_run0Rows.map Grid.ofRows
private theorem box27823_13_gram35_run0_eq : (box27823_13_gram34_left.bind (run row27823Orientation.signs 32 0x913090a4a9b3a062a352a5b160b1a281ba2061a8a394a194a094a372a06282b160b182a1ba81a981a281321061a8a18484938193903121b073b861b898b391b3b753b25353b143b1b031)) = box27823_13_gram35_run0 := by decide +kernel

private def box27823_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram35_run0.bind (run row27823Orientation.signs 5 0x913090a4a9b3a062a352))).map Grid.toRows)
private def box27823_13_gram35_run32 : Option (Grid 12) := box27823_13_gram35_run32Rows.map Grid.ofRows
private theorem box27823_13_gram35_run32_eq : (box27823_13_gram35_run0.bind (run row27823Orientation.signs 5 0x913090a4a9b3a062a352)) = box27823_13_gram35_run32 := by decide +kernel

private theorem box27823_13_gram35_run : box27823_13_gram34_left.bind (run row27823Orientation.signs 37 0x913090a4a9b3a062a352a5b160b1a281ba2061a8a394a194a094a372a06282b160b182a1ba81a981a281321061a8a18484938193903121b073b861b898b391b3b753b25353b143b1b031) = box27823_13_gram35_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0x913090a4a9b3a062a352a5b160b1a281ba2061a8a394a194a094a372a06282b160b182a1ba81a981a281321061a8a18484938193903121b073b861b898b391b3b753b25353b143b1b031 box27823_13_gram35_run0_eq (box27823_13_gram35_run32_eq)

def box27823_13_gram35 : Tree 12 := .close 37 0x913090a4a9b3a062a352a5b160b1a281ba2061a8a394a194a094a372a06282b160b182a1ba81a981a281321061a8a18484938193903121b073b861b898b391b3b753b25353b143b1b031
private theorem box27823_13_gram35_checked : box27823_13_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram35_run (by decide +kernel)

private def box27823_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram34_right.bind (run row27823Orientation.signs 31 0xb25121b0a253b251321021b0a5b332b160b1b251403161b021b073b8a3b4b493b7534391ba81b25121b073b861b8b78598b385b391b381b3b25353b1b031))).map Grid.toRows)
private def box27823_13_gram36_run0 : Option (Grid 12) := box27823_13_gram36_run0Rows.map Grid.ofRows
private theorem box27823_13_gram36_run0_eq : (box27823_13_gram34_right.bind (run row27823Orientation.signs 31 0xb25121b0a253b251321021b0a5b332b160b1b251403161b021b073b8a3b4b493b7534391ba81b25121b073b861b8b78598b385b391b381b3b25353b1b031)) = box27823_13_gram36_run0 := by decide +kernel

private theorem box27823_13_gram36_run : box27823_13_gram34_right.bind (run row27823Orientation.signs 31 0xb25121b0a253b251321021b0a5b332b160b1b251403161b021b073b8a3b4b493b7534391ba81b25121b073b861b8b78598b385b391b381b3b25353b1b031) = box27823_13_gram36_run0 :=
  box27823_13_gram36_run0_eq

private def box27823_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram36_run0 0 0 1 11 (82486584152900) false).map Grid.toRows)
private def box27823_13_gram36_left : Option (Grid 12) := box27823_13_gram36_leftRows.map Grid.ofRows
private theorem box27823_13_gram36_left_eq : splitChild? row27823Orientation.signs box27823_13_gram36_run0 0 0 1 11 (82486584152900) false = box27823_13_gram36_left := by decide +kernel

private def box27823_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram36_run0 0 0 1 11 (82486584152900) true).map Grid.toRows)
private def box27823_13_gram36_right : Option (Grid 12) := box27823_13_gram36_rightRows.map Grid.ofRows
private theorem box27823_13_gram36_right_eq : splitChild? row27823Orientation.signs box27823_13_gram36_run0 0 0 1 11 (82486584152900) true = box27823_13_gram36_right := by decide +kernel

private def box27823_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram36_left.bind (run row27823Orientation.signs 32 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b182b14391ba818261b251502161b021b0a180b210321061b8a086a3b4a5b391b381b380b3b493a253a372a06253b143b132b180b160b150b1b251b03161b021b0))).map Grid.toRows)
private def box27823_13_gram37_run0 : Option (Grid 12) := box27823_13_gram37_run0Rows.map Grid.ofRows
private theorem box27823_13_gram37_run0_eq : (box27823_13_gram36_left.bind (run row27823Orientation.signs 32 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b182b14391ba818261b251502161b021b0a180b210321061b8a086a3b4a5b391b381b380b3b493a253a372a06253b143b132b180b160b150b1b251b03161b021b0)) = box27823_13_gram37_run0 := by decide +kernel

private def box27823_13_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram37_run0.bind (run row27823Orientation.signs 15 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b1))).map Grid.toRows)
private def box27823_13_gram37_run32 : Option (Grid 12) := box27823_13_gram37_run32Rows.map Grid.ofRows
private theorem box27823_13_gram37_run32_eq : (box27823_13_gram37_run0.bind (run row27823Orientation.signs 15 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b1)) = box27823_13_gram37_run32 := by decide +kernel

private theorem box27823_13_gram37_run : box27823_13_gram36_left.bind (run row27823Orientation.signs 47 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b182b14391ba818261b251502161b021b0a180b210321061b8a086a3b4a5b391b381b380b3b493a253a372a06253b143b132b180b160b150b1b251b03161b021b0) = box27823_13_gram37_run32 :=
  run_from_eq row27823Orientation.signs 32 15 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b182b14391ba818261b251502161b021b0a180b210321061b8a086a3b4a5b391b381b380b3b493a253a372a06253b143b132b180b160b150b1b251b03161b021b0 box27823_13_gram37_run0_eq (box27823_13_gram37_run32_eq)

def box27823_13_gram37 : Tree 12 := .close 47 0xb4a0ba20b21021a8a184a084a2b3b4938493a053a3b2a582a082a37285b182b14391ba818261b251502161b021b0a180b210321061b8a086a3b4a5b391b381b380b3b493a253a372a06253b143b132b180b160b150b1b251b03161b021b0
private theorem box27823_13_gram37_checked : box27823_13_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram37_run (by decide +kernel)

private def box27823_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram36_right.bind (run row27823Orientation.signs 22 0xa094a9b3a062a352a5b1a3b160b1ba81a981a281826190314031ba2161b021b061a8a184849343b182b1b031))).map Grid.toRows)
private def box27823_13_gram38_run0 : Option (Grid 12) := box27823_13_gram38_run0Rows.map Grid.ofRows
private theorem box27823_13_gram38_run0_eq : (box27823_13_gram36_right.bind (run row27823Orientation.signs 22 0xa094a9b3a062a352a5b1a3b160b1ba81a981a281826190314031ba2161b021b061a8a184849343b182b1b031)) = box27823_13_gram38_run0 := by decide +kernel

private theorem box27823_13_gram38_run : box27823_13_gram36_right.bind (run row27823Orientation.signs 22 0xa094a9b3a062a352a5b1a3b160b1ba81a981a281826190314031ba2161b021b061a8a184849343b182b1b031) = box27823_13_gram38_run0 :=
  box27823_13_gram38_run0_eq

def box27823_13_gram38 : Tree 12 := .close 22 0xa094a9b3a062a352a5b1a3b160b1ba81a981a281826190314031ba2161b021b061a8a184849343b182b1b031
private theorem box27823_13_gram38_checked : box27823_13_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram38_run (by decide +kernel)

def box27823_13_gram36 : Tree 12 := .split 31 0xb25121b0a253b251321021b0a5b332b160b1b251403161b021b073b8a3b4b493b7534391ba81b25121b073b861b8b78598b385b391b381b3b25353b1b031 1 11 (82486584152900) box27823_13_gram37 box27823_13_gram38
private theorem box27823_13_gram36_checked : box27823_13_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram34_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram36_run box27823_13_gram36_left_eq box27823_13_gram36_right_eq box27823_13_gram37_checked box27823_13_gram38_checked

def box27823_13_gram34 : Tree 12 := .split 3 0x859384b1a3b1 3 11 (-87858843408972) box27823_13_gram35 box27823_13_gram36
private theorem box27823_13_gram34_checked : box27823_13_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram34_run box27823_13_gram34_left_eq box27823_13_gram34_right_eq box27823_13_gram35_checked box27823_13_gram36_checked

private def box27823_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram33_right.bind (run row27823Orientation.signs 5 0xa1b8849343b1ba81b041))).map Grid.toRows)
private def box27823_13_gram39_run0 : Option (Grid 12) := box27823_13_gram39_run0Rows.map Grid.ofRows
private theorem box27823_13_gram39_run0_eq : (box27823_13_gram33_right.bind (run row27823Orientation.signs 5 0xa1b8849343b1ba81b041)) = box27823_13_gram39_run0 := by decide +kernel

private theorem box27823_13_gram39_run : box27823_13_gram33_right.bind (run row27823Orientation.signs 5 0xa1b8849343b1ba81b041) = box27823_13_gram39_run0 :=
  box27823_13_gram39_run0_eq

private def box27823_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram39_run0 0 0 3 11 (-87858843408972) false).map Grid.toRows)
private def box27823_13_gram39_left : Option (Grid 12) := box27823_13_gram39_leftRows.map Grid.ofRows
private theorem box27823_13_gram39_left_eq : splitChild? row27823Orientation.signs box27823_13_gram39_run0 0 0 3 11 (-87858843408972) false = box27823_13_gram39_left := by decide +kernel

private def box27823_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram39_run0 0 0 3 11 (-87858843408972) true).map Grid.toRows)
private def box27823_13_gram39_right : Option (Grid 12) := box27823_13_gram39_rightRows.map Grid.ofRows
private theorem box27823_13_gram39_right_eq : splitChild? row27823Orientation.signs box27823_13_gram39_run0 0 0 3 11 (-87858843408972) true = box27823_13_gram39_right := by decide +kernel

private def box27823_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram39_left.bind (run row27823Orientation.signs 32 0xa2b061b3a062a2b063b9a062b2539681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091a0414031a18498b391b380b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_13_gram40_run0 : Option (Grid 12) := box27823_13_gram40_run0Rows.map Grid.ofRows
private theorem box27823_13_gram40_run0_eq : (box27823_13_gram39_left.bind (run row27823Orientation.signs 32 0xa2b061b3a062a2b063b9a062b2539681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091a0414031a18498b391b380b3b4938493b25343b150b1b031)) = box27823_13_gram40_run0 := by decide +kernel

private def box27823_13_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram40_run0.bind (run row27823Orientation.signs 2 0xa2b061b3))).map Grid.toRows)
private def box27823_13_gram40_run32 : Option (Grid 12) := box27823_13_gram40_run32Rows.map Grid.ofRows
private theorem box27823_13_gram40_run32_eq : (box27823_13_gram40_run0.bind (run row27823Orientation.signs 2 0xa2b061b3)) = box27823_13_gram40_run32 := by decide +kernel

private theorem box27823_13_gram40_run : box27823_13_gram39_left.bind (run row27823Orientation.signs 34 0xa2b061b3a062a2b063b9a062b2539681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091a0414031a18498b391b380b3b4938493b25343b150b1b031) = box27823_13_gram40_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0xa2b061b3a062a2b063b9a062b2539681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091a0414031a18498b391b380b3b4938493b25343b150b1b031 box27823_13_gram40_run0_eq (box27823_13_gram40_run32_eq)

private def box27823_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram40_run32 0 0 1 11 (97741706556565) false).map Grid.toRows)
private def box27823_13_gram40_left : Option (Grid 12) := box27823_13_gram40_leftRows.map Grid.ofRows
private theorem box27823_13_gram40_left_eq : splitChild? row27823Orientation.signs box27823_13_gram40_run32 0 0 1 11 (97741706556565) false = box27823_13_gram40_left := by decide +kernel

private def box27823_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram40_run32 0 0 1 11 (97741706556565) true).map Grid.toRows)
private def box27823_13_gram40_right : Option (Grid 12) := box27823_13_gram40_rightRows.map Grid.ofRows
private theorem box27823_13_gram40_right_eq : splitChild? row27823Orientation.signs box27823_13_gram40_run32 0 0 1 11 (97741706556565) true = box27823_13_gram40_right := by decide +kernel

private def box27823_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram40_left.bind (run row27823Orientation.signs 20 0xb42042bab2a642a6b0a4a06260b1ba81ba21a2b021b061a8a18481b3b253a06284b153b160b1b031))).map Grid.toRows)
private def box27823_13_gram41_run0 : Option (Grid 12) := box27823_13_gram41_run0Rows.map Grid.ofRows
private theorem box27823_13_gram41_run0_eq : (box27823_13_gram40_left.bind (run row27823Orientation.signs 20 0xb42042bab2a642a6b0a4a06260b1ba81ba21a2b021b061a8a18481b3b253a06284b153b160b1b031)) = box27823_13_gram41_run0 := by decide +kernel

private theorem box27823_13_gram41_run : box27823_13_gram40_left.bind (run row27823Orientation.signs 20 0xb42042bab2a642a6b0a4a06260b1ba81ba21a2b021b061a8a18481b3b253a06284b153b160b1b031) = box27823_13_gram41_run0 :=
  box27823_13_gram41_run0_eq

def box27823_13_gram41 : Tree 12 := .close 20 0xb42042bab2a642a6b0a4a06260b1ba81ba21a2b021b061a8a18481b3b253a06284b153b160b1b031
private theorem box27823_13_gram41_checked : box27823_13_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram41_run (by decide +kernel)

private def box27823_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram40_right.bind (run row27823Orientation.signs 14 0xba20b21021a771b5a0b4b0a4b493a0b243b140b1ba81b781b041b031))).map Grid.toRows)
private def box27823_13_gram42_run0 : Option (Grid 12) := box27823_13_gram42_run0Rows.map Grid.ofRows
private theorem box27823_13_gram42_run0_eq : (box27823_13_gram40_right.bind (run row27823Orientation.signs 14 0xba20b21021a771b5a0b4b0a4b493a0b243b140b1ba81b781b041b031)) = box27823_13_gram42_run0 := by decide +kernel

private theorem box27823_13_gram42_run : box27823_13_gram40_right.bind (run row27823Orientation.signs 14 0xba20b21021a771b5a0b4b0a4b493a0b243b140b1ba81b781b041b031) = box27823_13_gram42_run0 :=
  box27823_13_gram42_run0_eq

def box27823_13_gram42 : Tree 12 := .close 14 0xba20b21021a771b5a0b4b0a4b493a0b243b140b1ba81b781b041b031
private theorem box27823_13_gram42_checked : box27823_13_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram42_run (by decide +kernel)

def box27823_13_gram40 : Tree 12 := .split 34 0xa2b061b3a062a2b063b9a062b2539681534160b4a09461b354b1a2b1a981549063b964a8a184849390838091a0414031a18498b391b380b3b4938493b25343b150b1b031 1 11 (97741706556565) box27823_13_gram41 box27823_13_gram42
private theorem box27823_13_gram40_checked : box27823_13_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram40_run box27823_13_gram40_left_eq box27823_13_gram40_right_eq box27823_13_gram41_checked box27823_13_gram42_checked

private def box27823_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram39_right.bind (run row27823Orientation.signs 19 0xba81a981a281a051215097b861b882b5a18498b3a5b395b385b391b381b3b75353b150b1b031))).map Grid.toRows)
private def box27823_13_gram43_run0 : Option (Grid 12) := box27823_13_gram43_run0Rows.map Grid.ofRows
private theorem box27823_13_gram43_run0_eq : (box27823_13_gram39_right.bind (run row27823Orientation.signs 19 0xba81a981a281a051215097b861b882b5a18498b3a5b395b385b391b381b3b75353b150b1b031)) = box27823_13_gram43_run0 := by decide +kernel

private theorem box27823_13_gram43_run : box27823_13_gram39_right.bind (run row27823Orientation.signs 19 0xba81a981a281a051215097b861b882b5a18498b3a5b395b385b391b381b3b75353b150b1b031) = box27823_13_gram43_run0 :=
  box27823_13_gram43_run0_eq

private def box27823_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram43_run0 0 0 1 11 (97741706556565) false).map Grid.toRows)
private def box27823_13_gram43_left : Option (Grid 12) := box27823_13_gram43_leftRows.map Grid.ofRows
private theorem box27823_13_gram43_left_eq : splitChild? row27823Orientation.signs box27823_13_gram43_run0 0 0 1 11 (97741706556565) false = box27823_13_gram43_left := by decide +kernel

private def box27823_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram43_run0 0 0 1 11 (97741706556565) true).map Grid.toRows)
private def box27823_13_gram43_right : Option (Grid 12) := box27823_13_gram43_rightRows.map Grid.ofRows
private theorem box27823_13_gram43_right_eq : splitChild? row27823Orientation.signs box27823_13_gram43_run0 0 0 1 11 (97741706556565) true = box27823_13_gram43_right := by decide +kernel

private def box27823_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram43_left.bind (run row27823Orientation.signs 26 0xba40ba20a094b493a06243b160b14391ba81a9814031a2b061b0a094a18491b381b38493b2539053a06284b153b160b150b1b031))).map Grid.toRows)
private def box27823_13_gram44_run0 : Option (Grid 12) := box27823_13_gram44_run0Rows.map Grid.ofRows
private theorem box27823_13_gram44_run0_eq : (box27823_13_gram43_left.bind (run row27823Orientation.signs 26 0xba40ba20a094b493a06243b160b14391ba81a9814031a2b061b0a094a18491b381b38493b2539053a06284b153b160b150b1b031)) = box27823_13_gram44_run0 := by decide +kernel

private theorem box27823_13_gram44_run : box27823_13_gram43_left.bind (run row27823Orientation.signs 26 0xba40ba20a094b493a06243b160b14391ba81a9814031a2b061b0a094a18491b381b38493b2539053a06284b153b160b150b1b031) = box27823_13_gram44_run0 :=
  box27823_13_gram44_run0_eq

def box27823_13_gram44 : Tree 12 := .close 26 0xba40ba20a094b493a06243b160b14391ba81a9814031a2b061b0a094a18491b381b38493b2539053a06284b153b160b150b1b031
private theorem box27823_13_gram44_checked : box27823_13_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram43_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram44_run (by decide +kernel)

private def box27823_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram43_right.bind (run row27823Orientation.signs 25 0xba40ba20b0a4a094a072a9814031a2b07095a094a18495b391b381b3b4938493b2539053a06253b143b160b150b1ba81b031))).map Grid.toRows)
private def box27823_13_gram45_run0 : Option (Grid 12) := box27823_13_gram45_run0Rows.map Grid.ofRows
private theorem box27823_13_gram45_run0_eq : (box27823_13_gram43_right.bind (run row27823Orientation.signs 25 0xba40ba20b0a4a094a072a9814031a2b07095a094a18495b391b381b3b4938493b2539053a06253b143b160b150b1ba81b031)) = box27823_13_gram45_run0 := by decide +kernel

private theorem box27823_13_gram45_run : box27823_13_gram43_right.bind (run row27823Orientation.signs 25 0xba40ba20b0a4a094a072a9814031a2b07095a094a18495b391b381b3b4938493b2539053a06253b143b160b150b1ba81b031) = box27823_13_gram45_run0 :=
  box27823_13_gram45_run0_eq

def box27823_13_gram45 : Tree 12 := .close 25 0xba40ba20b0a4a094a072a9814031a2b07095a094a18495b391b381b3b4938493b2539053a06253b143b160b150b1ba81b031
private theorem box27823_13_gram45_checked : box27823_13_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram45_run (by decide +kernel)

def box27823_13_gram43 : Tree 12 := .split 19 0xba81a981a281a051215097b861b882b5a18498b3a5b395b385b391b381b3b75353b150b1b031 1 11 (97741706556565) box27823_13_gram44 box27823_13_gram45
private theorem box27823_13_gram43_checked : box27823_13_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram43_run box27823_13_gram43_left_eq box27823_13_gram43_right_eq box27823_13_gram44_checked box27823_13_gram45_checked

def box27823_13_gram39 : Tree 12 := .split 5 0xa1b8849343b1ba81b041 3 11 (-87858843408972) box27823_13_gram40 box27823_13_gram43
private theorem box27823_13_gram39_checked : box27823_13_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram39_run box27823_13_gram39_left_eq box27823_13_gram39_right_eq box27823_13_gram40_checked box27823_13_gram43_checked

def box27823_13_gram33 : Tree 12 := .split 0 0x0 1 11 (90114145354733) box27823_13_gram34 box27823_13_gram39
private theorem box27823_13_gram33_checked : box27823_13_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram33_run box27823_13_gram33_left_eq box27823_13_gram33_right_eq box27823_13_gram34_checked box27823_13_gram39_checked

private theorem box27823_13_gram46_run : box27823_13_gram32_right.bind (run row27823Orientation.signs 0 0x0) = box27823_13_gram32_right :=
  run_from_zero row27823Orientation.signs 0 box27823_13_gram32_right

private def box27823_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram32_right 0 0 1 11 (90114145354733) false).map Grid.toRows)
private def box27823_13_gram46_left : Option (Grid 12) := box27823_13_gram46_leftRows.map Grid.ofRows
private theorem box27823_13_gram46_left_eq : splitChild? row27823Orientation.signs box27823_13_gram32_right 0 0 1 11 (90114145354733) false = box27823_13_gram46_left := by decide +kernel

private def box27823_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram32_right 0 0 1 11 (90114145354733) true).map Grid.toRows)
private def box27823_13_gram46_right : Option (Grid 12) := box27823_13_gram46_rightRows.map Grid.ofRows
private theorem box27823_13_gram46_right_eq : splitChild? row27823Orientation.signs box27823_13_gram32_right 0 0 1 11 (90114145354733) true = box27823_13_gram46_right := by decide +kernel

private def box27823_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram46_left.bind (run row27823Orientation.signs 7 0x3210ba81b25121b0b210b251b031))).map Grid.toRows)
private def box27823_13_gram47_run0 : Option (Grid 12) := box27823_13_gram47_run0Rows.map Grid.ofRows
private theorem box27823_13_gram47_run0_eq : (box27823_13_gram46_left.bind (run row27823Orientation.signs 7 0x3210ba81b25121b0b210b251b031)) = box27823_13_gram47_run0 := by decide +kernel

private theorem box27823_13_gram47_run : box27823_13_gram46_left.bind (run row27823Orientation.signs 7 0x3210ba81b25121b0b210b251b031) = box27823_13_gram47_run0 :=
  box27823_13_gram47_run0_eq

private def box27823_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram47_run0 0 0 3 11 (-70665543035646) false).map Grid.toRows)
private def box27823_13_gram47_left : Option (Grid 12) := box27823_13_gram47_leftRows.map Grid.ofRows
private theorem box27823_13_gram47_left_eq : splitChild? row27823Orientation.signs box27823_13_gram47_run0 0 0 3 11 (-70665543035646) false = box27823_13_gram47_left := by decide +kernel

private def box27823_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram47_run0 0 0 3 11 (-70665543035646) true).map Grid.toRows)
private def box27823_13_gram47_right : Option (Grid 12) := box27823_13_gram47_rightRows.map Grid.ofRows
private theorem box27823_13_gram47_right_eq : splitChild? row27823Orientation.signs box27823_13_gram47_run0 0 0 3 11 (-70665543035646) true = box27823_13_gram47_right := by decide +kernel

private def box27823_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram47_left.bind (run row27823Orientation.signs 32 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba818261b251403161b021b08490321061b8a3b4a2b3b4938193a18282b160b143918091ba818261b251903161b021b061b898b3a2b391b381b380b3a3b153b1b031))).map Grid.toRows)
private def box27823_13_gram48_run0 : Option (Grid 12) := box27823_13_gram48_run0Rows.map Grid.ofRows
private theorem box27823_13_gram48_run0_eq : (box27823_13_gram47_left.bind (run row27823Orientation.signs 32 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba818261b251403161b021b08490321061b8a3b4a2b3b4938193a18282b160b143918091ba818261b251903161b021b061b898b3a2b391b381b380b3a3b153b1b031)) = box27823_13_gram48_run0 := by decide +kernel

private def box27823_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram48_run0.bind (run row27823Orientation.signs 26 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba81))).map Grid.toRows)
private def box27823_13_gram48_run32 : Option (Grid 12) := box27823_13_gram48_run32Rows.map Grid.ofRows
private theorem box27823_13_gram48_run32_eq : (box27823_13_gram48_run0.bind (run row27823Orientation.signs 26 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba81)) = box27823_13_gram48_run32 := by decide +kernel

private theorem box27823_13_gram48_run : box27823_13_gram47_left.bind (run row27823Orientation.signs 58 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba818261b251403161b021b08490321061b8a3b4a2b3b4938193a18282b160b143918091ba818261b251903161b021b061b898b3a2b391b381b380b3a3b153b1b031) = box27823_13_gram48_run32 :=
  run_from_eq row27823Orientation.signs 32 26 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba818261b251403161b021b08490321061b8a3b4a2b3b4938193a18282b160b143918091ba818261b251903161b021b061b898b3a2b391b381b380b3a3b153b1b031 box27823_13_gram48_run0_eq (box27823_13_gram48_run32_eq)

def box27823_13_gram48 : Tree 12 := .close 58 0xa094a9b3a062a352a5b1a3b132b160b1a981a281b2618261ba21a82161b021b0321061a8a184a2b382b3a182a3b132b160b1ba818261b251403161b021b08490321061b8a3b4a2b3b4938193a18282b160b143918091ba818261b251903161b021b061b898b3a2b391b381b380b3a3b153b1b031
private theorem box27823_13_gram48_checked : box27823_13_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram48_run (by decide +kernel)

private def box27823_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram47_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_13_gram49_run0 : Option (Grid 12) := box27823_13_gram49_run0Rows.map Grid.ofRows
private theorem box27823_13_gram49_run0_eq : (box27823_13_gram47_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_13_gram49_run0 := by decide +kernel

private theorem box27823_13_gram49_run : box27823_13_gram47_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_13_gram49_run0 :=
  box27823_13_gram49_run0_eq

def box27823_13_gram49 : Tree 12 := .close 1 0x98b3
private theorem box27823_13_gram49_checked : box27823_13_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram49_run (by decide +kernel)

def box27823_13_gram47 : Tree 12 := .split 7 0x3210ba81b25121b0b210b251b031 3 11 (-70665543035646) box27823_13_gram48 box27823_13_gram49
private theorem box27823_13_gram47_checked : box27823_13_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram47_run box27823_13_gram47_left_eq box27823_13_gram47_right_eq box27823_13_gram48_checked box27823_13_gram49_checked

private def box27823_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram46_right.bind (run row27823Orientation.signs 4 0xa1b8859353b1b781))).map Grid.toRows)
private def box27823_13_gram50_run0 : Option (Grid 12) := box27823_13_gram50_run0Rows.map Grid.ofRows
private theorem box27823_13_gram50_run0_eq : (box27823_13_gram46_right.bind (run row27823Orientation.signs 4 0xa1b8859353b1b781)) = box27823_13_gram50_run0 := by decide +kernel

private theorem box27823_13_gram50_run : box27823_13_gram46_right.bind (run row27823Orientation.signs 4 0xa1b8859353b1b781) = box27823_13_gram50_run0 :=
  box27823_13_gram50_run0_eq

private def box27823_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram50_run0 0 0 3 11 (-70665543035646) false).map Grid.toRows)
private def box27823_13_gram50_left : Option (Grid 12) := box27823_13_gram50_leftRows.map Grid.ofRows
private theorem box27823_13_gram50_left_eq : splitChild? row27823Orientation.signs box27823_13_gram50_run0 0 0 3 11 (-70665543035646) false = box27823_13_gram50_left := by decide +kernel

private def box27823_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram50_run0 0 0 3 11 (-70665543035646) true).map Grid.toRows)
private def box27823_13_gram50_right : Option (Grid 12) := box27823_13_gram50_rightRows.map Grid.ofRows
private theorem box27823_13_gram50_right_eq : splitChild? row27823Orientation.signs box27823_13_gram50_run0 0 0 3 11 (-70665543035646) true = box27823_13_gram50_right := by decide +kernel

private def box27823_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram50_left.bind (run row27823Orientation.signs 32 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1a981a2b061b0a094a1848493a06260b143918091ba81a981a2819031403161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031))).map Grid.toRows)
private def box27823_13_gram51_run0 : Option (Grid 12) := box27823_13_gram51_run0Rows.map Grid.ofRows
private theorem box27823_13_gram51_run0_eq : (box27823_13_gram50_left.bind (run row27823Orientation.signs 32 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1a981a2b061b0a094a1848493a06260b143918091ba81a981a2819031403161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031)) = box27823_13_gram51_run0 := by decide +kernel

private def box27823_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram51_run0.bind (run row27823Orientation.signs 28 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1))).map Grid.toRows)
private def box27823_13_gram51_run32 : Option (Grid 12) := box27823_13_gram51_run32Rows.map Grid.ofRows
private theorem box27823_13_gram51_run32_eq : (box27823_13_gram51_run0.bind (run row27823Orientation.signs 28 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1)) = box27823_13_gram51_run32 := by decide +kernel

private theorem box27823_13_gram51_run : box27823_13_gram50_left.bind (run row27823Orientation.signs 60 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1a981a2b061b0a094a1848493a06260b143918091ba81a981a2819031403161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031) = box27823_13_gram51_run32 :=
  run_from_eq row27823Orientation.signs 32 28 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1a981a2b061b0a094a1848493a06260b143918091ba81a981a2819031403161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031 box27823_13_gram51_run0_eq (box27823_13_gram51_run32_eq)

private def box27823_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram51_run32 0 0 1 11 (97741706556565) false).map Grid.toRows)
private def box27823_13_gram51_left : Option (Grid 12) := box27823_13_gram51_leftRows.map Grid.ofRows
private theorem box27823_13_gram51_left_eq : splitChild? row27823Orientation.signs box27823_13_gram51_run32 0 0 1 11 (97741706556565) false = box27823_13_gram51_left := by decide +kernel

private def box27823_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram51_run32 0 0 1 11 (97741706556565) true).map Grid.toRows)
private def box27823_13_gram51_right : Option (Grid 12) := box27823_13_gram51_rightRows.map Grid.ofRows
private theorem box27823_13_gram51_right_eq : splitChild? row27823Orientation.signs box27823_13_gram51_run32 0 0 1 11 (97741706556565) true = box27823_13_gram51_right := by decide +kernel

private def box27823_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram51_left.bind (run row27823Orientation.signs 20 0xa81080a4a194a094a0628491a981a281826161b021b0a180a19491b381b380b3a06282b160b1b031))).map Grid.toRows)
private def box27823_13_gram52_run0 : Option (Grid 12) := box27823_13_gram52_run0Rows.map Grid.ofRows
private theorem box27823_13_gram52_run0_eq : (box27823_13_gram51_left.bind (run row27823Orientation.signs 20 0xa81080a4a194a094a0628491a981a281826161b021b0a180a19491b381b380b3a06282b160b1b031)) = box27823_13_gram52_run0 := by decide +kernel

private theorem box27823_13_gram52_run : box27823_13_gram51_left.bind (run row27823Orientation.signs 20 0xa81080a4a194a094a0628491a981a281826161b021b0a180a19491b381b380b3a06282b160b1b031) = box27823_13_gram52_run0 :=
  box27823_13_gram52_run0_eq

def box27823_13_gram52 : Tree 12 := .close 20 0xa81080a4a194a094a0628491a981a281826161b021b0a180a19491b381b380b3a06282b160b1b031
private theorem box27823_13_gram52_checked : box27823_13_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box27823_13_gram52_run (by decide +kernel)

private def box27823_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram51_right.bind (run row27823Orientation.signs 32 0x521050b821a771b5b0a480a4a194a094b4938493a07285b184b143b18091a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b391b381b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180))).map Grid.toRows)
private def box27823_13_gram53_run0 : Option (Grid 12) := box27823_13_gram53_run0Rows.map Grid.ofRows
private theorem box27823_13_gram53_run0_eq : (box27823_13_gram51_right.bind (run row27823Orientation.signs 32 0x521050b821a771b5b0a480a4a194a094b4938493a07285b184b143b18091a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b391b381b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180)) = box27823_13_gram53_run0 := by decide +kernel

private def box27823_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram53_run0.bind (run row27823Orientation.signs 9 0x521050b821a771b5b0a480a4a194a094b493))).map Grid.toRows)
private def box27823_13_gram53_run32 : Option (Grid 12) := box27823_13_gram53_run32Rows.map Grid.ofRows
private theorem box27823_13_gram53_run32_eq : (box27823_13_gram53_run0.bind (run row27823Orientation.signs 9 0x521050b821a771b5b0a480a4a194a094b493)) = box27823_13_gram53_run32 := by decide +kernel

private theorem box27823_13_gram53_run : box27823_13_gram51_right.bind (run row27823Orientation.signs 41 0x521050b821a771b5b0a480a4a194a094b4938493a07285b184b143b18091a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b391b381b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180) = box27823_13_gram53_run32 :=
  run_from_eq row27823Orientation.signs 32 9 0x521050b821a771b5b0a480a4a194a094b4938493a07285b184b143b18091a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b391b381b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180 box27823_13_gram53_run0_eq (box27823_13_gram53_run32_eq)

def box27823_13_gram53 : Tree 12 := .close 41 0x521050b821a771b5b0a480a4a194a094b4938493a07285b184b143b18091a981b781a2b0a1b0b4a0ba4071b57095b785a09495b385b391b381b3b2539053a06253b160b150b1ba81a981b481b031a2b0a180
private theorem box27823_13_gram53_checked : box27823_13_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram53_run (by decide +kernel)

def box27823_13_gram51 : Tree 12 := .split 60 0xa094a184a062ba81a981a2b084a0a180a062a2b0a094a184a062ba81a981a2b084a0a180a094a184a062a981a2b084a0a180a094a06260b1a981a2b061b0a094a1848493a06260b143918091ba81a981a2819031403161b021b097b861b8b785a18498b395b385b391b381b380b38493b25353b143b1b031 1 11 (97741706556565) box27823_13_gram52 box27823_13_gram53
private theorem box27823_13_gram51_checked : box27823_13_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram51_run box27823_13_gram51_left_eq box27823_13_gram51_right_eq box27823_13_gram52_checked box27823_13_gram53_checked

private def box27823_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram50_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_13_gram54_run0 : Option (Grid 12) := box27823_13_gram54_run0Rows.map Grid.ofRows
private theorem box27823_13_gram54_run0_eq : (box27823_13_gram50_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_13_gram54_run0 := by decide +kernel

private theorem box27823_13_gram54_run : box27823_13_gram50_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_13_gram54_run0 :=
  box27823_13_gram54_run0_eq

def box27823_13_gram54 : Tree 12 := .close 1 0x98b3
private theorem box27823_13_gram54_checked : box27823_13_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram54_run (by decide +kernel)

def box27823_13_gram50 : Tree 12 := .split 4 0xa1b8859353b1b781 3 11 (-70665543035646) box27823_13_gram51 box27823_13_gram54
private theorem box27823_13_gram50_checked : box27823_13_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram50_run box27823_13_gram50_left_eq box27823_13_gram50_right_eq box27823_13_gram51_checked box27823_13_gram54_checked

def box27823_13_gram46 : Tree 12 := .split 0 0x0 1 11 (90114145354733) box27823_13_gram47 box27823_13_gram50
private theorem box27823_13_gram46_checked : box27823_13_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram46_run box27823_13_gram46_left_eq box27823_13_gram46_right_eq box27823_13_gram47_checked box27823_13_gram50_checked

def box27823_13_gram32 : Tree 12 := .split 2 0xa1b8b041 3 11 (-79262193222309) box27823_13_gram33 box27823_13_gram46
private theorem box27823_13_gram32_checked : box27823_13_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_13_gram32_run box27823_13_gram32_left_eq box27823_13_gram32_right_eq box27823_13_gram33_checked box27823_13_gram46_checked

def box27823_13_gram24 : Tree 12 := .split 0 0x0 1 11 (74859022951068) box27823_13_gram25 box27823_13_gram32
private theorem box27823_13_gram24_checked : box27823_13_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram24_run box27823_13_gram24_left_eq box27823_13_gram24_right_eq box27823_13_gram25_checked box27823_13_gram32_checked

private def box27823_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram23_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_13_gram55_run0 : Option (Grid 12) := box27823_13_gram55_run0Rows.map Grid.ofRows
private theorem box27823_13_gram55_run0_eq : (box27823_13_gram23_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_13_gram55_run0 := by decide +kernel

private theorem box27823_13_gram55_run : box27823_13_gram23_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_13_gram55_run0 :=
  box27823_13_gram55_run0_eq

def box27823_13_gram55 : Tree 12 := .close 1 0x98b3
private theorem box27823_13_gram55_checked : box27823_13_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_13_gram55_run (by decide +kernel)

def box27823_13_gram23 : Tree 12 := .split 1 0x21b5 3 11 (-62068892848982) box27823_13_gram24 box27823_13_gram55
theorem box27823_13_gram23_checked : box27823_13_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_13_gram23_run box27823_13_gram23_left_eq box27823_13_gram23_right_eq box27823_13_gram24_checked box27823_13_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
