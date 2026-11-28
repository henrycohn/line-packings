module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box11.Bounds

/-! # Gram checks for row 27823 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box27823_11_gram24_run0 : Option (Grid 12) := box27823_11_gram24_run0Rows.map Grid.ofRows
private theorem box27823_11_gram24_run0_eq : (box27823_11_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8)) = box27823_11_gram24_run0 := by decide +kernel

private theorem box27823_11_gram24_run : box27823_11_gram0_right.bind (run row27823Orientation.signs 1 0xa3b8) = box27823_11_gram24_run0 :=
  box27823_11_gram24_run0_eq

private def box27823_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram24_run0 0 0 1 11 (105171804034838) false).map Grid.toRows)
private def box27823_11_gram24_left : Option (Grid 12) := box27823_11_gram24_leftRows.map Grid.ofRows
private theorem box27823_11_gram24_left_eq : splitChild? row27823Orientation.signs box27823_11_gram24_run0 0 0 1 11 (105171804034838) false = box27823_11_gram24_left := by decide +kernel

private def box27823_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram24_run0 0 0 1 11 (105171804034838) true).map Grid.toRows)
private def box27823_11_gram24_right : Option (Grid 12) := box27823_11_gram24_rightRows.map Grid.ofRows
private theorem box27823_11_gram24_right_eq : splitChild? row27823Orientation.signs box27823_11_gram24_run0 0 0 1 11 (105171804034838) true = box27823_11_gram24_right := by decide +kernel

private theorem box27823_11_gram25_run : box27823_11_gram24_left.bind (run row27823Orientation.signs 0 0x0) = box27823_11_gram24_left :=
  run_from_zero row27823Orientation.signs 0 box27823_11_gram24_left

private def box27823_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram24_left 0 0 3 11 (-61556675618417) false).map Grid.toRows)
private def box27823_11_gram25_left : Option (Grid 12) := box27823_11_gram25_leftRows.map Grid.ofRows
private theorem box27823_11_gram25_left_eq : splitChild? row27823Orientation.signs box27823_11_gram24_left 0 0 3 11 (-61556675618417) false = box27823_11_gram25_left := by decide +kernel

private def box27823_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram24_left 0 0 3 11 (-61556675618417) true).map Grid.toRows)
private def box27823_11_gram25_right : Option (Grid 12) := box27823_11_gram25_rightRows.map Grid.ofRows
private theorem box27823_11_gram25_right_eq : splitChild? row27823Orientation.signs box27823_11_gram24_left 0 0 3 11 (-61556675618417) true = box27823_11_gram25_right := by decide +kernel

private theorem box27823_11_gram26_run : box27823_11_gram25_left.bind (run row27823Orientation.signs 0 0x0) = box27823_11_gram25_left :=
  run_from_zero row27823Orientation.signs 0 box27823_11_gram25_left

private def box27823_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram25_left 0 0 1 11 (72371079617204) false).map Grid.toRows)
private def box27823_11_gram26_left : Option (Grid 12) := box27823_11_gram26_leftRows.map Grid.ofRows
private theorem box27823_11_gram26_left_eq : splitChild? row27823Orientation.signs box27823_11_gram25_left 0 0 1 11 (72371079617204) false = box27823_11_gram26_left := by decide +kernel

private def box27823_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram25_left 0 0 1 11 (72371079617204) true).map Grid.toRows)
private def box27823_11_gram26_right : Option (Grid 12) := box27823_11_gram26_rightRows.map Grid.ofRows
private theorem box27823_11_gram26_right_eq : splitChild? row27823Orientation.signs box27823_11_gram25_left 0 0 1 11 (72371079617204) true = box27823_11_gram26_right := by decide +kernel

private def box27823_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram26_left.bind (run row27823Orientation.signs 25 0x32b1b2512130321032b1b2512130321032b1b25121303210213032b1b2512130321032b1b25121b0b251b051502121b5b031))).map Grid.toRows)
private def box27823_11_gram27_run0 : Option (Grid 12) := box27823_11_gram27_run0Rows.map Grid.ofRows
private theorem box27823_11_gram27_run0_eq : (box27823_11_gram26_left.bind (run row27823Orientation.signs 25 0x32b1b2512130321032b1b2512130321032b1b25121303210213032b1b2512130321032b1b25121b0b251b051502121b5b031)) = box27823_11_gram27_run0 := by decide +kernel

private theorem box27823_11_gram27_run : box27823_11_gram26_left.bind (run row27823Orientation.signs 25 0x32b1b2512130321032b1b2512130321032b1b25121303210213032b1b2512130321032b1b25121b0b251b051502121b5b031) = box27823_11_gram27_run0 :=
  box27823_11_gram27_run0_eq

private def box27823_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram27_run0 0 0 3 11 (-79587028225077) false).map Grid.toRows)
private def box27823_11_gram27_left : Option (Grid 12) := box27823_11_gram27_leftRows.map Grid.ofRows
private theorem box27823_11_gram27_left_eq : splitChild? row27823Orientation.signs box27823_11_gram27_run0 0 0 3 11 (-79587028225077) false = box27823_11_gram27_left := by decide +kernel

private def box27823_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram27_run0 0 0 3 11 (-79587028225077) true).map Grid.toRows)
private def box27823_11_gram27_right : Option (Grid 12) := box27823_11_gram27_rightRows.map Grid.ofRows
private theorem box27823_11_gram27_right_eq : splitChild? row27823Orientation.signs box27823_11_gram27_run0 0 0 3 11 (-79587028225077) true = box27823_11_gram27_right := by decide +kernel

private def box27823_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram27_left.bind (run row27823Orientation.signs 1 0x5021))).map Grid.toRows)
private def box27823_11_gram28_run0 : Option (Grid 12) := box27823_11_gram28_run0Rows.map Grid.ofRows
private theorem box27823_11_gram28_run0_eq : (box27823_11_gram27_left.bind (run row27823Orientation.signs 1 0x5021)) = box27823_11_gram28_run0 := by decide +kernel

private theorem box27823_11_gram28_run : box27823_11_gram27_left.bind (run row27823Orientation.signs 1 0x5021) = box27823_11_gram28_run0 :=
  box27823_11_gram28_run0_eq

private def box27823_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram28_run0 0 0 1 11 (55970717408387) false).map Grid.toRows)
private def box27823_11_gram28_left : Option (Grid 12) := box27823_11_gram28_leftRows.map Grid.ofRows
private theorem box27823_11_gram28_left_eq : splitChild? row27823Orientation.signs box27823_11_gram28_run0 0 0 1 11 (55970717408387) false = box27823_11_gram28_left := by decide +kernel

private def box27823_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram28_run0 0 0 1 11 (55970717408387) true).map Grid.toRows)
private def box27823_11_gram28_right : Option (Grid 12) := box27823_11_gram28_rightRows.map Grid.ofRows
private theorem box27823_11_gram28_right_eq : splitChild? row27823Orientation.signs box27823_11_gram28_run0 0 0 1 11 (55970717408387) true = box27823_11_gram28_right := by decide +kernel

private def box27823_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram28_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_11_gram29_run0 : Option (Grid 12) := box27823_11_gram29_run0Rows.map Grid.ofRows
private theorem box27823_11_gram29_run0_eq : (box27823_11_gram28_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_11_gram29_run0 := by decide +kernel

private theorem box27823_11_gram29_run : box27823_11_gram28_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_11_gram29_run0 :=
  box27823_11_gram29_run0_eq

def box27823_11_gram29 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_11_gram29_checked : box27823_11_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram29_run (by decide +kernel)

private def box27823_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram28_right.bind (run row27823Orientation.signs 15 0xb25121b03210b051502121b0b21081b3849384b143b1b051b031502121b0))).map Grid.toRows)
private def box27823_11_gram30_run0 : Option (Grid 12) := box27823_11_gram30_run0Rows.map Grid.ofRows
private theorem box27823_11_gram30_run0_eq : (box27823_11_gram28_right.bind (run row27823Orientation.signs 15 0xb25121b03210b051502121b0b21081b3849384b143b1b051b031502121b0)) = box27823_11_gram30_run0 := by decide +kernel

private theorem box27823_11_gram30_run : box27823_11_gram28_right.bind (run row27823Orientation.signs 15 0xb25121b03210b051502121b0b21081b3849384b143b1b051b031502121b0) = box27823_11_gram30_run0 :=
  box27823_11_gram30_run0_eq

private def box27823_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram30_run0 0 0 3 11 (-88602204528407) false).map Grid.toRows)
private def box27823_11_gram30_left : Option (Grid 12) := box27823_11_gram30_leftRows.map Grid.ofRows
private theorem box27823_11_gram30_left_eq : splitChild? row27823Orientation.signs box27823_11_gram30_run0 0 0 3 11 (-88602204528407) false = box27823_11_gram30_left := by decide +kernel

private def box27823_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram30_run0 0 0 3 11 (-88602204528407) true).map Grid.toRows)
private def box27823_11_gram30_right : Option (Grid 12) := box27823_11_gram30_rightRows.map Grid.ofRows
private theorem box27823_11_gram30_right_eq : splitChild? row27823Orientation.signs box27823_11_gram30_run0 0 0 3 11 (-88602204528407) true = box27823_11_gram30_right := by decide +kernel

private def box27823_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram30_left.bind (run row27823Orientation.signs 21 0xa062a281a0816081a821a02161b061a8a18461b38493819382b180b1439163b998b391b381b380b343b1))).map Grid.toRows)
private def box27823_11_gram31_run0 : Option (Grid 12) := box27823_11_gram31_run0Rows.map Grid.ofRows
private theorem box27823_11_gram31_run0_eq : (box27823_11_gram30_left.bind (run row27823Orientation.signs 21 0xa062a281a0816081a821a02161b061a8a18461b38493819382b180b1439163b998b391b381b380b343b1)) = box27823_11_gram31_run0 := by decide +kernel

private theorem box27823_11_gram31_run : box27823_11_gram30_left.bind (run row27823Orientation.signs 21 0xa062a281a0816081a821a02161b061a8a18461b38493819382b180b1439163b998b391b381b380b343b1) = box27823_11_gram31_run0 :=
  box27823_11_gram31_run0_eq

def box27823_11_gram31 : Tree 12 := .close 21 0xa062a281a0816081a821a02161b061a8a18461b38493819382b180b1439163b998b391b381b380b343b1
private theorem box27823_11_gram31_checked : box27823_11_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram31_run (by decide +kernel)

private def box27823_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram30_right.bind (run row27823Orientation.signs 32 0x321032b921a892b6a1848193965365b282b18491a2818261b2519231632161b08490213063205310b210521063b861b8a19498b395b382b391b381b380b3905360b2605253b132b180b150b1b231b031))).map Grid.toRows)
private def box27823_11_gram32_run0 : Option (Grid 12) := box27823_11_gram32_run0Rows.map Grid.ofRows
private theorem box27823_11_gram32_run0_eq : (box27823_11_gram30_right.bind (run row27823Orientation.signs 32 0x321032b921a892b6a1848193965365b282b18491a2818261b2519231632161b08490213063205310b210521063b861b8a19498b395b382b391b381b380b3905360b2605253b132b180b150b1b231b031)) = box27823_11_gram32_run0 := by decide +kernel

private def box27823_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram32_run0.bind (run row27823Orientation.signs 8 0x321032b921a892b6a1848193965365b2))).map Grid.toRows)
private def box27823_11_gram32_run32 : Option (Grid 12) := box27823_11_gram32_run32Rows.map Grid.ofRows
private theorem box27823_11_gram32_run32_eq : (box27823_11_gram32_run0.bind (run row27823Orientation.signs 8 0x321032b921a892b6a1848193965365b2)) = box27823_11_gram32_run32 := by decide +kernel

private theorem box27823_11_gram32_run : box27823_11_gram30_right.bind (run row27823Orientation.signs 40 0x321032b921a892b6a1848193965365b282b18491a2818261b2519231632161b08490213063205310b210521063b861b8a19498b395b382b391b381b380b3905360b2605253b132b180b150b1b231b031) = box27823_11_gram32_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0x321032b921a892b6a1848193965365b282b18491a2818261b2519231632161b08490213063205310b210521063b861b8a19498b395b382b391b381b380b3905360b2605253b132b180b150b1b231b031 box27823_11_gram32_run0_eq (box27823_11_gram32_run32_eq)

def box27823_11_gram32 : Tree 12 := .close 40 0x321032b921a892b6a1848193965365b282b18491a2818261b2519231632161b08490213063205310b210521063b861b8a19498b395b382b391b381b380b3905360b2605253b132b180b150b1b231b031
private theorem box27823_11_gram32_checked : box27823_11_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram32_run (by decide +kernel)

def box27823_11_gram30 : Tree 12 := .split 15 0xb25121b03210b051502121b0b21081b3849384b143b1b051b031502121b0 3 11 (-88602204528407) box27823_11_gram31 box27823_11_gram32
private theorem box27823_11_gram30_checked : box27823_11_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram30_run box27823_11_gram30_left_eq box27823_11_gram30_right_eq box27823_11_gram31_checked box27823_11_gram32_checked

def box27823_11_gram28 : Tree 12 := .split 1 0x5021 1 11 (55970717408387) box27823_11_gram29 box27823_11_gram30
private theorem box27823_11_gram28_checked : box27823_11_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram28_run box27823_11_gram28_left_eq box27823_11_gram28_right_eq box27823_11_gram29_checked box27823_11_gram30_checked

private def box27823_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram27_right.bind (run row27823Orientation.signs 29 0x21b621b3b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b251b051b231b031502121303210))).map Grid.toRows)
private def box27823_11_gram33_run0 : Option (Grid 12) := box27823_11_gram33_run0Rows.map Grid.ofRows
private theorem box27823_11_gram33_run0_eq : (box27823_11_gram27_right.bind (run row27823Orientation.signs 29 0x21b621b3b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b251b051b231b031502121303210)) = box27823_11_gram33_run0 := by decide +kernel

private theorem box27823_11_gram33_run : box27823_11_gram27_right.bind (run row27823Orientation.signs 29 0x21b621b3b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b251b051b231b031502121303210) = box27823_11_gram33_run0 :=
  box27823_11_gram33_run0_eq

def box27823_11_gram33 : Tree 12 := .close 29 0x21b621b3b26363b2613232b1b251b231632161b021306320321063b861b881b321b360b2b152605232b150b1b251b051b231b031502121303210
private theorem box27823_11_gram33_checked : box27823_11_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram33_run (by decide +kernel)

def box27823_11_gram27 : Tree 12 := .split 25 0x32b1b2512130321032b1b2512130321032b1b25121303210213032b1b2512130321032b1b25121b0b251b051502121b5b031 3 11 (-79587028225077) box27823_11_gram28 box27823_11_gram33
private theorem box27823_11_gram27_checked : box27823_11_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram26_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram27_run box27823_11_gram27_left_eq box27823_11_gram27_right_eq box27823_11_gram28_checked box27823_11_gram33_checked

private def box27823_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram26_right.bind (run row27823Orientation.signs 2 0xa1b8b041))).map Grid.toRows)
private def box27823_11_gram34_run0 : Option (Grid 12) := box27823_11_gram34_run0Rows.map Grid.ofRows
private theorem box27823_11_gram34_run0_eq : (box27823_11_gram26_right.bind (run row27823Orientation.signs 2 0xa1b8b041)) = box27823_11_gram34_run0 := by decide +kernel

private theorem box27823_11_gram34_run : box27823_11_gram26_right.bind (run row27823Orientation.signs 2 0xa1b8b041) = box27823_11_gram34_run0 :=
  box27823_11_gram34_run0_eq

private def box27823_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram34_run0 0 0 3 11 (-79587028225077) false).map Grid.toRows)
private def box27823_11_gram34_left : Option (Grid 12) := box27823_11_gram34_leftRows.map Grid.ofRows
private theorem box27823_11_gram34_left_eq : splitChild? row27823Orientation.signs box27823_11_gram34_run0 0 0 3 11 (-79587028225077) false = box27823_11_gram34_left := by decide +kernel

private def box27823_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram34_run0 0 0 3 11 (-79587028225077) true).map Grid.toRows)
private def box27823_11_gram34_right : Option (Grid 12) := box27823_11_gram34_rightRows.map Grid.ofRows
private theorem box27823_11_gram34_right_eq : splitChild? row27823Orientation.signs box27823_11_gram34_run0 0 0 3 11 (-79587028225077) true = box27823_11_gram34_right := by decide +kernel

private def box27823_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram34_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_11_gram35_run0 : Option (Grid 12) := box27823_11_gram35_run0Rows.map Grid.ofRows
private theorem box27823_11_gram35_run0_eq : (box27823_11_gram34_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_11_gram35_run0 := by decide +kernel

private theorem box27823_11_gram35_run : box27823_11_gram34_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_11_gram35_run0 :=
  box27823_11_gram35_run0_eq

private def box27823_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram35_run0 0 0 1 11 (88771441826021) false).map Grid.toRows)
private def box27823_11_gram35_left : Option (Grid 12) := box27823_11_gram35_leftRows.map Grid.ofRows
private theorem box27823_11_gram35_left_eq : splitChild? row27823Orientation.signs box27823_11_gram35_run0 0 0 1 11 (88771441826021) false = box27823_11_gram35_left := by decide +kernel

private def box27823_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram35_run0 0 0 1 11 (88771441826021) true).map Grid.toRows)
private def box27823_11_gram35_right : Option (Grid 12) := box27823_11_gram35_rightRows.map Grid.ofRows
private theorem box27823_11_gram35_right_eq : splitChild? row27823Orientation.signs box27823_11_gram35_run0 0 0 1 11 (88771441826021) true = box27823_11_gram35_right := by decide +kernel

private def box27823_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram35_left.bind (run row27823Orientation.signs 1 0x84b1))).map Grid.toRows)
private def box27823_11_gram36_run0 : Option (Grid 12) := box27823_11_gram36_run0Rows.map Grid.ofRows
private theorem box27823_11_gram36_run0_eq : (box27823_11_gram35_left.bind (run row27823Orientation.signs 1 0x84b1)) = box27823_11_gram36_run0 := by decide +kernel

private theorem box27823_11_gram36_run : box27823_11_gram35_left.bind (run row27823Orientation.signs 1 0x84b1) = box27823_11_gram36_run0 :=
  box27823_11_gram36_run0_eq

private def box27823_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram36_run0 0 0 3 11 (-88602204528407) false).map Grid.toRows)
private def box27823_11_gram36_left : Option (Grid 12) := box27823_11_gram36_leftRows.map Grid.ofRows
private theorem box27823_11_gram36_left_eq : splitChild? row27823Orientation.signs box27823_11_gram36_run0 0 0 3 11 (-88602204528407) false = box27823_11_gram36_left := by decide +kernel

private def box27823_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram36_run0 0 0 3 11 (-88602204528407) true).map Grid.toRows)
private def box27823_11_gram36_right : Option (Grid 12) := box27823_11_gram36_rightRows.map Grid.ofRows
private theorem box27823_11_gram36_right_eq : splitChild? row27823Orientation.signs box27823_11_gram36_run0 0 0 3 11 (-88602204528407) true = box27823_11_gram36_right := by decide +kernel

private def box27823_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram36_left.bind (run row27823Orientation.signs 24 0x913090a4a06260b1a981a28161a8a18482b1403161b8a194849381934391a98121b098b391b381b3b25353b143b1b031))).map Grid.toRows)
private def box27823_11_gram37_run0 : Option (Grid 12) := box27823_11_gram37_run0Rows.map Grid.ofRows
private theorem box27823_11_gram37_run0_eq : (box27823_11_gram36_left.bind (run row27823Orientation.signs 24 0x913090a4a06260b1a981a28161a8a18482b1403161b8a194849381934391a98121b098b391b381b3b25353b143b1b031)) = box27823_11_gram37_run0 := by decide +kernel

private theorem box27823_11_gram37_run : box27823_11_gram36_left.bind (run row27823Orientation.signs 24 0x913090a4a06260b1a981a28161a8a18482b1403161b8a194849381934391a98121b098b391b381b3b25353b143b1b031) = box27823_11_gram37_run0 :=
  box27823_11_gram37_run0_eq

def box27823_11_gram37 : Tree 12 := .close 24 0x913090a4a06260b1a981a28161a8a18482b1403161b8a194849381934391a98121b098b391b381b3b25353b143b1b031
private theorem box27823_11_gram37_checked : box27823_11_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram37_run (by decide +kernel)

private def box27823_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram36_right.bind (run row27823Orientation.signs 9 0x4031321063b9439198b391b381b3b253b031))).map Grid.toRows)
private def box27823_11_gram38_run0 : Option (Grid 12) := box27823_11_gram38_run0Rows.map Grid.ofRows
private theorem box27823_11_gram38_run0_eq : (box27823_11_gram36_right.bind (run row27823Orientation.signs 9 0x4031321063b9439198b391b381b3b253b031)) = box27823_11_gram38_run0 := by decide +kernel

private theorem box27823_11_gram38_run : box27823_11_gram36_right.bind (run row27823Orientation.signs 9 0x4031321063b9439198b391b381b3b253b031) = box27823_11_gram38_run0 :=
  box27823_11_gram38_run0_eq

private def box27823_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram38_run0 0 0 1 11 (80571260721612) false).map Grid.toRows)
private def box27823_11_gram38_left : Option (Grid 12) := box27823_11_gram38_leftRows.map Grid.ofRows
private theorem box27823_11_gram38_left_eq : splitChild? row27823Orientation.signs box27823_11_gram38_run0 0 0 1 11 (80571260721612) false = box27823_11_gram38_left := by decide +kernel

private def box27823_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram38_run0 0 0 1 11 (80571260721612) true).map Grid.toRows)
private def box27823_11_gram38_right : Option (Grid 12) := box27823_11_gram38_rightRows.map Grid.ofRows
private theorem box27823_11_gram38_right_eq : splitChild? row27823Orientation.signs box27823_11_gram38_run0 0 0 1 11 (80571260721612) true = box27823_11_gram38_right := by decide +kernel

private def box27823_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram38_left.bind (run row27823Orientation.signs 25 0x321032b921a892b681a4a1848493a18282b143919681a281b2618261923161b021b0b210321061b891b381b3b251b03121b0))).map Grid.toRows)
private def box27823_11_gram39_run0 : Option (Grid 12) := box27823_11_gram39_run0Rows.map Grid.ofRows
private theorem box27823_11_gram39_run0_eq : (box27823_11_gram38_left.bind (run row27823Orientation.signs 25 0x321032b921a892b681a4a1848493a18282b143919681a281b2618261923161b021b0b210321061b891b381b3b251b03121b0)) = box27823_11_gram39_run0 := by decide +kernel

private theorem box27823_11_gram39_run : box27823_11_gram38_left.bind (run row27823Orientation.signs 25 0x321032b921a892b681a4a1848493a18282b143919681a281b2618261923161b021b0b210321061b891b381b3b251b03121b0) = box27823_11_gram39_run0 :=
  box27823_11_gram39_run0_eq

def box27823_11_gram39 : Tree 12 := .close 25 0x321032b921a892b681a4a1848493a18282b143919681a281b2618261923161b021b0b210321061b891b381b3b251b03121b0
private theorem box27823_11_gram39_checked : box27823_11_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram39_run (by decide +kernel)

private def box27823_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram38_right.bind (run row27823Orientation.signs 31 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b26182619031ba2161b021b0325061a8a3b4a18491b381b361b3b493849384b143b150b1ba81b031))).map Grid.toRows)
private def box27823_11_gram40_run0 : Option (Grid 12) := box27823_11_gram40_run0Rows.map Grid.ofRows
private theorem box27823_11_gram40_run0_eq : (box27823_11_gram38_right.bind (run row27823Orientation.signs 31 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b26182619031ba2161b021b0325061a8a3b4a18491b381b361b3b493849384b143b150b1ba81b031)) = box27823_11_gram40_run0 := by decide +kernel

private theorem box27823_11_gram40_run : box27823_11_gram38_right.bind (run row27823Orientation.signs 31 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b26182619031ba2161b021b0325061a8a3b4a18491b381b361b3b493849384b143b150b1ba81b031) = box27823_11_gram40_run0 :=
  box27823_11_gram40_run0_eq

def box27823_11_gram40 : Tree 12 := .close 31 0xa094a9b3a3b2a062a3b132b160b1b2a1ba81a981a281b26182619031ba2161b021b0325061a8a3b4a18491b381b361b3b493849384b143b150b1ba81b031
private theorem box27823_11_gram40_checked : box27823_11_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram38_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram40_run (by decide +kernel)

def box27823_11_gram38 : Tree 12 := .split 9 0x4031321063b9439198b391b381b3b253b031 1 11 (80571260721612) box27823_11_gram39 box27823_11_gram40
private theorem box27823_11_gram38_checked : box27823_11_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram38_run box27823_11_gram38_left_eq box27823_11_gram38_right_eq box27823_11_gram39_checked box27823_11_gram40_checked

def box27823_11_gram36 : Tree 12 := .split 1 0x84b1 3 11 (-88602204528407) box27823_11_gram37 box27823_11_gram38
private theorem box27823_11_gram36_checked : box27823_11_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram36_run box27823_11_gram36_left_eq box27823_11_gram36_right_eq box27823_11_gram37_checked box27823_11_gram38_checked

private def box27823_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram35_right.bind (run row27823Orientation.signs 8 0x4031a1b861b8849384b143b1ba81b041))).map Grid.toRows)
private def box27823_11_gram41_run0 : Option (Grid 12) := box27823_11_gram41_run0Rows.map Grid.ofRows
private theorem box27823_11_gram41_run0_eq : (box27823_11_gram35_right.bind (run row27823Orientation.signs 8 0x4031a1b861b8849384b143b1ba81b041)) = box27823_11_gram41_run0 := by decide +kernel

private theorem box27823_11_gram41_run : box27823_11_gram35_right.bind (run row27823Orientation.signs 8 0x4031a1b861b8849384b143b1ba81b041) = box27823_11_gram41_run0 :=
  box27823_11_gram41_run0_eq

private def box27823_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram41_run0 0 0 3 11 (-88602204528407) false).map Grid.toRows)
private def box27823_11_gram41_left : Option (Grid 12) := box27823_11_gram41_leftRows.map Grid.ofRows
private theorem box27823_11_gram41_left_eq : splitChild? row27823Orientation.signs box27823_11_gram41_run0 0 0 3 11 (-88602204528407) false = box27823_11_gram41_left := by decide +kernel

private def box27823_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram41_run0 0 0 3 11 (-88602204528407) true).map Grid.toRows)
private def box27823_11_gram41_right : Option (Grid 12) := box27823_11_gram41_rightRows.map Grid.ofRows
private theorem box27823_11_gram41_right_eq : splitChild? row27823Orientation.signs box27823_11_gram41_run0 0 0 3 11 (-88602204528407) true = box27823_11_gram41_right := by decide +kernel

private def box27823_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram41_left.bind (run row27823Orientation.signs 31 0xa2b0a062a2b0a062b253534160b4a09454b1a2b1a981a0415490914064a861a8a1848493908380914031215098b395b391b380b3b493b25343b150b1b031))).map Grid.toRows)
private def box27823_11_gram42_run0 : Option (Grid 12) := box27823_11_gram42_run0Rows.map Grid.ofRows
private theorem box27823_11_gram42_run0_eq : (box27823_11_gram41_left.bind (run row27823Orientation.signs 31 0xa2b0a062a2b0a062b253534160b4a09454b1a2b1a981a0415490914064a861a8a1848493908380914031215098b395b391b380b3b493b25343b150b1b031)) = box27823_11_gram42_run0 := by decide +kernel

private theorem box27823_11_gram42_run : box27823_11_gram41_left.bind (run row27823Orientation.signs 31 0xa2b0a062a2b0a062b253534160b4a09454b1a2b1a981a0415490914064a861a8a1848493908380914031215098b395b391b380b3b493b25343b150b1b031) = box27823_11_gram42_run0 :=
  box27823_11_gram42_run0_eq

private def box27823_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram42_run0 0 0 1 11 (96971622930429) false).map Grid.toRows)
private def box27823_11_gram42_left : Option (Grid 12) := box27823_11_gram42_leftRows.map Grid.ofRows
private theorem box27823_11_gram42_left_eq : splitChild? row27823Orientation.signs box27823_11_gram42_run0 0 0 1 11 (96971622930429) false = box27823_11_gram42_left := by decide +kernel

private def box27823_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram42_run0 0 0 1 11 (96971622930429) true).map Grid.toRows)
private def box27823_11_gram42_right : Option (Grid 12) := box27823_11_gram42_rightRows.map Grid.ofRows
private theorem box27823_11_gram42_right_eq : splitChild? row27823Orientation.signs box27823_11_gram42_run0 0 0 1 11 (96971622930429) true = box27823_11_gram42_right := by decide +kernel

private def box27823_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram42_left.bind (run row27823Orientation.signs 14 0xa062a2b0b2a0ba40ba2060b4a094b2539053a06253b160b150b1b031))).map Grid.toRows)
private def box27823_11_gram43_run0 : Option (Grid 12) := box27823_11_gram43_run0Rows.map Grid.ofRows
private theorem box27823_11_gram43_run0_eq : (box27823_11_gram42_left.bind (run row27823Orientation.signs 14 0xa062a2b0b2a0ba40ba2060b4a094b2539053a06253b160b150b1b031)) = box27823_11_gram43_run0 := by decide +kernel

private theorem box27823_11_gram43_run : box27823_11_gram42_left.bind (run row27823Orientation.signs 14 0xa062a2b0b2a0ba40ba2060b4a094b2539053a06253b160b150b1b031) = box27823_11_gram43_run0 :=
  box27823_11_gram43_run0_eq

def box27823_11_gram43 : Tree 12 := .close 14 0xa062a2b0b2a0ba40ba2060b4a094b2539053a06253b160b150b1b031
private theorem box27823_11_gram43_checked : box27823_11_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram43_run (by decide +kernel)

private def box27823_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram42_right.bind (run row27823Orientation.signs 27 0xa094a9b39083a062a352a532a5b1a3b0a2b0321021a771b560b4a394a094a18480b3b4938493a0b260b243b140b1ba81b781b041b031))).map Grid.toRows)
private def box27823_11_gram44_run0 : Option (Grid 12) := box27823_11_gram44_run0Rows.map Grid.ofRows
private theorem box27823_11_gram44_run0_eq : (box27823_11_gram42_right.bind (run row27823Orientation.signs 27 0xa094a9b39083a062a352a532a5b1a3b0a2b0321021a771b560b4a394a094a18480b3b4938493a0b260b243b140b1ba81b781b041b031)) = box27823_11_gram44_run0 := by decide +kernel

private theorem box27823_11_gram44_run : box27823_11_gram42_right.bind (run row27823Orientation.signs 27 0xa094a9b39083a062a352a532a5b1a3b0a2b0321021a771b560b4a394a094a18480b3b4938493a0b260b243b140b1ba81b781b041b031) = box27823_11_gram44_run0 :=
  box27823_11_gram44_run0_eq

def box27823_11_gram44 : Tree 12 := .close 27 0xa094a9b39083a062a352a532a5b1a3b0a2b0321021a771b560b4a394a094a18480b3b4938493a0b260b243b140b1ba81b781b041b031
private theorem box27823_11_gram44_checked : box27823_11_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram44_run (by decide +kernel)

def box27823_11_gram42 : Tree 12 := .split 31 0xa2b0a062a2b0a062b253534160b4a09454b1a2b1a981a0415490914064a861a8a1848493908380914031215098b395b391b380b3b493b25343b150b1b031 1 11 (96971622930429) box27823_11_gram43 box27823_11_gram44
private theorem box27823_11_gram42_checked : box27823_11_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram42_run box27823_11_gram42_left_eq box27823_11_gram42_right_eq box27823_11_gram43_checked box27823_11_gram44_checked

private def box27823_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram41_right.bind (run row27823Orientation.signs 27 0xa2b0a094a06260b1a981a2b061a8a094a18484939053a062ba81a981a281a04121b0a18498b395b391b381b3b25353b160b150b1b031))).map Grid.toRows)
private def box27823_11_gram45_run0 : Option (Grid 12) := box27823_11_gram45_run0Rows.map Grid.ofRows
private theorem box27823_11_gram45_run0_eq : (box27823_11_gram41_right.bind (run row27823Orientation.signs 27 0xa2b0a094a06260b1a981a2b061a8a094a18484939053a062ba81a981a281a04121b0a18498b395b391b381b3b25353b160b150b1b031)) = box27823_11_gram45_run0 := by decide +kernel

private theorem box27823_11_gram45_run : box27823_11_gram41_right.bind (run row27823Orientation.signs 27 0xa2b0a094a06260b1a981a2b061a8a094a18484939053a062ba81a981a281a04121b0a18498b395b391b381b3b25353b160b150b1b031) = box27823_11_gram45_run0 :=
  box27823_11_gram45_run0_eq

private def box27823_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram45_run0 0 0 1 11 (96971622930429) false).map Grid.toRows)
private def box27823_11_gram45_left : Option (Grid 12) := box27823_11_gram45_leftRows.map Grid.ofRows
private theorem box27823_11_gram45_left_eq : splitChild? row27823Orientation.signs box27823_11_gram45_run0 0 0 1 11 (96971622930429) false = box27823_11_gram45_left := by decide +kernel

private def box27823_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram45_run0 0 0 1 11 (96971622930429) true).map Grid.toRows)
private def box27823_11_gram45_right : Option (Grid 12) := box27823_11_gram45_rightRows.map Grid.ofRows
private theorem box27823_11_gram45_right_eq : splitChild? row27823Orientation.signs box27823_11_gram45_run0 0 0 1 11 (96971622930429) true = box27823_11_gram45_right := by decide +kernel

private def box27823_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram45_left.bind (run row27823Orientation.signs 11 0xb4a0ba40ba20a094b493b2539053a06253b160b1b031))).map Grid.toRows)
private def box27823_11_gram46_run0 : Option (Grid 12) := box27823_11_gram46_run0Rows.map Grid.ofRows
private theorem box27823_11_gram46_run0_eq : (box27823_11_gram45_left.bind (run row27823Orientation.signs 11 0xb4a0ba40ba20a094b493b2539053a06253b160b1b031)) = box27823_11_gram46_run0 := by decide +kernel

private theorem box27823_11_gram46_run : box27823_11_gram45_left.bind (run row27823Orientation.signs 11 0xb4a0ba40ba20a094b493b2539053a06253b160b1b031) = box27823_11_gram46_run0 :=
  box27823_11_gram46_run0_eq

def box27823_11_gram46 : Tree 12 := .close 11 0xb4a0ba40ba20a094b493b2539053a06253b160b1b031
private theorem box27823_11_gram46_checked : box27823_11_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram46_run (by decide +kernel)

private def box27823_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram45_right.bind (run row27823Orientation.signs 32 0x80a4a0948493a06243b160b1a9814031a2b0b4a084a0a840b21061a821a771b5a094a18491b381b380b38493b2539053a06284b153b143b180b160b150b1ba81b781b031))).map Grid.toRows)
private def box27823_11_gram47_run0 : Option (Grid 12) := box27823_11_gram47_run0Rows.map Grid.ofRows
private theorem box27823_11_gram47_run0_eq : (box27823_11_gram45_right.bind (run row27823Orientation.signs 32 0x80a4a0948493a06243b160b1a9814031a2b0b4a084a0a840b21061a821a771b5a094a18491b381b380b38493b2539053a06284b153b143b180b160b150b1ba81b781b031)) = box27823_11_gram47_run0 := by decide +kernel

private def box27823_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram47_run0.bind (run row27823Orientation.signs 2 0x80a4a094))).map Grid.toRows)
private def box27823_11_gram47_run32 : Option (Grid 12) := box27823_11_gram47_run32Rows.map Grid.ofRows
private theorem box27823_11_gram47_run32_eq : (box27823_11_gram47_run0.bind (run row27823Orientation.signs 2 0x80a4a094)) = box27823_11_gram47_run32 := by decide +kernel

private theorem box27823_11_gram47_run : box27823_11_gram45_right.bind (run row27823Orientation.signs 34 0x80a4a0948493a06243b160b1a9814031a2b0b4a084a0a840b21061a821a771b5a094a18491b381b380b38493b2539053a06284b153b143b180b160b150b1ba81b781b031) = box27823_11_gram47_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0x80a4a0948493a06243b160b1a9814031a2b0b4a084a0a840b21061a821a771b5a094a18491b381b380b38493b2539053a06284b153b143b180b160b150b1ba81b781b031 box27823_11_gram47_run0_eq (box27823_11_gram47_run32_eq)

def box27823_11_gram47 : Tree 12 := .close 34 0x80a4a0948493a06243b160b1a9814031a2b0b4a084a0a840b21061a821a771b5a094a18491b381b380b38493b2539053a06284b153b143b180b160b150b1ba81b781b031
private theorem box27823_11_gram47_checked : box27823_11_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram47_run (by decide +kernel)

def box27823_11_gram45 : Tree 12 := .split 27 0xa2b0a094a06260b1a981a2b061a8a094a18484939053a062ba81a981a281a04121b0a18498b395b391b381b3b25353b160b150b1b031 1 11 (96971622930429) box27823_11_gram46 box27823_11_gram47
private theorem box27823_11_gram45_checked : box27823_11_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram45_run box27823_11_gram45_left_eq box27823_11_gram45_right_eq box27823_11_gram46_checked box27823_11_gram47_checked

def box27823_11_gram41 : Tree 12 := .split 8 0x4031a1b861b8849384b143b1ba81b041 3 11 (-88602204528407) box27823_11_gram42 box27823_11_gram45
private theorem box27823_11_gram41_checked : box27823_11_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram41_run box27823_11_gram41_left_eq box27823_11_gram41_right_eq box27823_11_gram42_checked box27823_11_gram45_checked

def box27823_11_gram35 : Tree 12 := .split 1 0x98b3 1 11 (88771441826021) box27823_11_gram36 box27823_11_gram41
private theorem box27823_11_gram35_checked : box27823_11_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram35_run box27823_11_gram35_left_eq box27823_11_gram35_right_eq box27823_11_gram36_checked box27823_11_gram41_checked

private theorem box27823_11_gram48_run : box27823_11_gram34_right.bind (run row27823Orientation.signs 0 0x0) = box27823_11_gram34_right :=
  run_from_zero row27823Orientation.signs 0 box27823_11_gram34_right

private def box27823_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram34_right 0 0 1 11 (88771441826021) false).map Grid.toRows)
private def box27823_11_gram48_left : Option (Grid 12) := box27823_11_gram48_leftRows.map Grid.ofRows
private theorem box27823_11_gram48_left_eq : splitChild? row27823Orientation.signs box27823_11_gram34_right 0 0 1 11 (88771441826021) false = box27823_11_gram48_left := by decide +kernel

private def box27823_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram34_right 0 0 1 11 (88771441826021) true).map Grid.toRows)
private def box27823_11_gram48_right : Option (Grid 12) := box27823_11_gram48_rightRows.map Grid.ofRows
private theorem box27823_11_gram48_right_eq : splitChild? row27823Orientation.signs box27823_11_gram34_right 0 0 1 11 (88771441826021) true = box27823_11_gram48_right := by decide +kernel

private def box27823_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram48_left.bind (run row27823Orientation.signs 2 0xb210b031))).map Grid.toRows)
private def box27823_11_gram49_run0 : Option (Grid 12) := box27823_11_gram49_run0Rows.map Grid.ofRows
private theorem box27823_11_gram49_run0_eq : (box27823_11_gram48_left.bind (run row27823Orientation.signs 2 0xb210b031)) = box27823_11_gram49_run0 := by decide +kernel

private theorem box27823_11_gram49_run : box27823_11_gram48_left.bind (run row27823Orientation.signs 2 0xb210b031) = box27823_11_gram49_run0 :=
  box27823_11_gram49_run0_eq

private def box27823_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram49_run0 0 0 3 11 (-70571851921747) false).map Grid.toRows)
private def box27823_11_gram49_left : Option (Grid 12) := box27823_11_gram49_leftRows.map Grid.ofRows
private theorem box27823_11_gram49_left_eq : splitChild? row27823Orientation.signs box27823_11_gram49_run0 0 0 3 11 (-70571851921747) false = box27823_11_gram49_left := by decide +kernel

private def box27823_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram49_run0 0 0 3 11 (-70571851921747) true).map Grid.toRows)
private def box27823_11_gram49_right : Option (Grid 12) := box27823_11_gram49_rightRows.map Grid.ofRows
private theorem box27823_11_gram49_right_eq : splitChild? row27823Orientation.signs box27823_11_gram49_run0 0 0 3 11 (-70571851921747) true = box27823_11_gram49_right := by decide +kernel

private def box27823_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram49_left.bind (run row27823Orientation.signs 17 0xb25121b08490b251403121b0819343918091b251903161b898b391b381b380b3b031))).map Grid.toRows)
private def box27823_11_gram50_run0 : Option (Grid 12) := box27823_11_gram50_run0Rows.map Grid.ofRows
private theorem box27823_11_gram50_run0_eq : (box27823_11_gram49_left.bind (run row27823Orientation.signs 17 0xb25121b08490b251403121b0819343918091b251903161b898b391b381b380b3b031)) = box27823_11_gram50_run0 := by decide +kernel

private theorem box27823_11_gram50_run : box27823_11_gram49_left.bind (run row27823Orientation.signs 17 0xb25121b08490b251403121b0819343918091b251903161b898b391b381b380b3b031) = box27823_11_gram50_run0 :=
  box27823_11_gram50_run0_eq

private def box27823_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram50_run0 0 0 1 11 (80571260721612) false).map Grid.toRows)
private def box27823_11_gram50_left : Option (Grid 12) := box27823_11_gram50_leftRows.map Grid.ofRows
private theorem box27823_11_gram50_left_eq : splitChild? row27823Orientation.signs box27823_11_gram50_run0 0 0 1 11 (80571260721612) false = box27823_11_gram50_left := by decide +kernel

private def box27823_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram50_run0 0 0 1 11 (80571260721612) true).map Grid.toRows)
private def box27823_11_gram50_right : Option (Grid 12) := box27823_11_gram50_rightRows.map Grid.ofRows
private theorem box27823_11_gram50_right_eq : splitChild? row27823Orientation.signs box27823_11_gram50_run0 0 0 1 11 (80571260721612) true = box27823_11_gram50_right := by decide +kernel

private def box27823_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram50_left.bind (run row27823Orientation.signs 10 0xa184a18282b1826161b021b08490b21080b1b031))).map Grid.toRows)
private def box27823_11_gram51_run0 : Option (Grid 12) := box27823_11_gram51_run0Rows.map Grid.ofRows
private theorem box27823_11_gram51_run0_eq : (box27823_11_gram50_left.bind (run row27823Orientation.signs 10 0xa184a18282b1826161b021b08490b21080b1b031)) = box27823_11_gram51_run0 := by decide +kernel

private theorem box27823_11_gram51_run : box27823_11_gram50_left.bind (run row27823Orientation.signs 10 0xa184a18282b1826161b021b08490b21080b1b031) = box27823_11_gram51_run0 :=
  box27823_11_gram51_run0_eq

def box27823_11_gram51 : Tree 12 := .close 10 0xa184a18282b1826161b021b08490b21080b1b031
private theorem box27823_11_gram51_checked : box27823_11_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram51_run (by decide +kernel)

private def box27823_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram50_right.bind (run row27823Orientation.signs 12 0xa82121b0a18481b3a18284b182b18261b251b03161b021b0))).map Grid.toRows)
private def box27823_11_gram52_run0 : Option (Grid 12) := box27823_11_gram52_run0Rows.map Grid.ofRows
private theorem box27823_11_gram52_run0_eq : (box27823_11_gram50_right.bind (run row27823Orientation.signs 12 0xa82121b0a18481b3a18284b182b18261b251b03161b021b0)) = box27823_11_gram52_run0 := by decide +kernel

private theorem box27823_11_gram52_run : box27823_11_gram50_right.bind (run row27823Orientation.signs 12 0xa82121b0a18481b3a18284b182b18261b251b03161b021b0) = box27823_11_gram52_run0 :=
  box27823_11_gram52_run0_eq

def box27823_11_gram52 : Tree 12 := .close 12 0xa82121b0a18481b3a18284b182b18261b251b03161b021b0
private theorem box27823_11_gram52_checked : box27823_11_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram52_run (by decide +kernel)

def box27823_11_gram50 : Tree 12 := .split 17 0xb25121b08490b251403121b0819343918091b251903161b898b391b381b380b3b031 1 11 (80571260721612) box27823_11_gram51 box27823_11_gram52
private theorem box27823_11_gram50_checked : box27823_11_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram50_run box27823_11_gram50_left_eq box27823_11_gram50_right_eq box27823_11_gram51_checked box27823_11_gram52_checked

private def box27823_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram49_right.bind (run row27823Orientation.signs 3 0x98b3b39898b3))).map Grid.toRows)
private def box27823_11_gram53_run0 : Option (Grid 12) := box27823_11_gram53_run0Rows.map Grid.ofRows
private theorem box27823_11_gram53_run0_eq : (box27823_11_gram49_right.bind (run row27823Orientation.signs 3 0x98b3b39898b3)) = box27823_11_gram53_run0 := by decide +kernel

private theorem box27823_11_gram53_run : box27823_11_gram49_right.bind (run row27823Orientation.signs 3 0x98b3b39898b3) = box27823_11_gram53_run0 :=
  box27823_11_gram53_run0_eq

def box27823_11_gram53 : Tree 12 := .close 3 0x98b3b39898b3
private theorem box27823_11_gram53_checked : box27823_11_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram53_run (by decide +kernel)

def box27823_11_gram49 : Tree 12 := .split 2 0xb210b031 3 11 (-70571851921747) box27823_11_gram50 box27823_11_gram53
private theorem box27823_11_gram49_checked : box27823_11_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram49_run box27823_11_gram49_left_eq box27823_11_gram49_right_eq box27823_11_gram50_checked box27823_11_gram53_checked

private def box27823_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram48_right.bind (run row27823Orientation.signs 6 0x321021b0a1b861b8b253b031))).map Grid.toRows)
private def box27823_11_gram54_run0 : Option (Grid 12) := box27823_11_gram54_run0Rows.map Grid.ofRows
private theorem box27823_11_gram54_run0_eq : (box27823_11_gram48_right.bind (run row27823Orientation.signs 6 0x321021b0a1b861b8b253b031)) = box27823_11_gram54_run0 := by decide +kernel

private theorem box27823_11_gram54_run : box27823_11_gram48_right.bind (run row27823Orientation.signs 6 0x321021b0a1b861b8b253b031) = box27823_11_gram54_run0 :=
  box27823_11_gram54_run0_eq

private def box27823_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram54_run0 0 0 3 11 (-70571851921747) false).map Grid.toRows)
private def box27823_11_gram54_left : Option (Grid 12) := box27823_11_gram54_leftRows.map Grid.ofRows
private theorem box27823_11_gram54_left_eq : splitChild? row27823Orientation.signs box27823_11_gram54_run0 0 0 3 11 (-70571851921747) false = box27823_11_gram54_left := by decide +kernel

private def box27823_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram54_run0 0 0 3 11 (-70571851921747) true).map Grid.toRows)
private def box27823_11_gram54_right : Option (Grid 12) := box27823_11_gram54_rightRows.map Grid.ofRows
private theorem box27823_11_gram54_right_eq : splitChild? row27823Orientation.signs box27823_11_gram54_run0 0 0 3 11 (-70571851921747) true = box27823_11_gram54_right := by decide +kernel

private def box27823_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram54_left.bind (run row27823Orientation.signs 32 0xa094ba81a981a180a184a062a2b084a0a062a2b0a062a2b0a094a062ba81a981a184849360b143918091a2819031403161b021b061b8a08698b382b391b381b380b3b25353b143b160b1b031))).map Grid.toRows)
private def box27823_11_gram55_run0 : Option (Grid 12) := box27823_11_gram55_run0Rows.map Grid.ofRows
private theorem box27823_11_gram55_run0_eq : (box27823_11_gram54_left.bind (run row27823Orientation.signs 32 0xa094ba81a981a180a184a062a2b084a0a062a2b0a062a2b0a094a062ba81a981a184849360b143918091a2819031403161b021b061b8a08698b382b391b381b380b3b25353b143b160b1b031)) = box27823_11_gram55_run0 := by decide +kernel

private def box27823_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram55_run0.bind (run row27823Orientation.signs 6 0xa094ba81a981a180a184a062))).map Grid.toRows)
private def box27823_11_gram55_run32 : Option (Grid 12) := box27823_11_gram55_run32Rows.map Grid.ofRows
private theorem box27823_11_gram55_run32_eq : (box27823_11_gram55_run0.bind (run row27823Orientation.signs 6 0xa094ba81a981a180a184a062)) = box27823_11_gram55_run32 := by decide +kernel

private theorem box27823_11_gram55_run : box27823_11_gram54_left.bind (run row27823Orientation.signs 38 0xa094ba81a981a180a184a062a2b084a0a062a2b0a062a2b0a094a062ba81a981a184849360b143918091a2819031403161b021b061b8a08698b382b391b381b380b3b25353b143b160b1b031) = box27823_11_gram55_run32 :=
  run_from_eq row27823Orientation.signs 32 6 0xa094ba81a981a180a184a062a2b084a0a062a2b0a062a2b0a094a062ba81a981a184849360b143918091a2819031403161b021b061b8a08698b382b391b381b380b3b25353b143b160b1b031 box27823_11_gram55_run0_eq (box27823_11_gram55_run32_eq)

private def box27823_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram55_run32 0 0 1 11 (96971622930429) false).map Grid.toRows)
private def box27823_11_gram55_left : Option (Grid 12) := box27823_11_gram55_leftRows.map Grid.ofRows
private theorem box27823_11_gram55_left_eq : splitChild? row27823Orientation.signs box27823_11_gram55_run32 0 0 1 11 (96971622930429) false = box27823_11_gram55_left := by decide +kernel

private def box27823_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram55_run32 0 0 1 11 (96971622930429) true).map Grid.toRows)
private def box27823_11_gram55_right : Option (Grid 12) := box27823_11_gram55_rightRows.map Grid.ofRows
private theorem box27823_11_gram55_right_eq : splitChild? row27823Orientation.signs box27823_11_gram55_run32 0 0 1 11 (96971622930429) true = box27823_11_gram55_right := by decide +kernel

private def box27823_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram55_left.bind (run row27823Orientation.signs 28 0xa094a9b3a3b2a062a3b1a2b160b1b2a1ba81a281b2618261a3419031ba2161b021b0a180b210321061a8a19491b381b380b3a062b031a2b0))).map Grid.toRows)
private def box27823_11_gram56_run0 : Option (Grid 12) := box27823_11_gram56_run0Rows.map Grid.ofRows
private theorem box27823_11_gram56_run0_eq : (box27823_11_gram55_left.bind (run row27823Orientation.signs 28 0xa094a9b3a3b2a062a3b1a2b160b1b2a1ba81a281b2618261a3419031ba2161b021b0a180b210321061a8a19491b381b380b3a062b031a2b0)) = box27823_11_gram56_run0 := by decide +kernel

private theorem box27823_11_gram56_run : box27823_11_gram55_left.bind (run row27823Orientation.signs 28 0xa094a9b3a3b2a062a3b1a2b160b1b2a1ba81a281b2618261a3419031ba2161b021b0a180b210321061a8a19491b381b380b3a062b031a2b0) = box27823_11_gram56_run0 :=
  box27823_11_gram56_run0_eq

def box27823_11_gram56 : Tree 12 := .close 28 0xa094a9b3a3b2a062a3b1a2b160b1b2a1ba81a281b2618261a3419031ba2161b021b0a180b210321061a8a19491b381b380b3a062b031a2b0
private theorem box27823_11_gram56_checked : box27823_11_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram56_run (by decide +kernel)

private def box27823_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram55_right.bind (run row27823Orientation.signs 21 0xa094a062a9814031a2b0a1b0ba40a09491b381b3b4939053a06253b143b160b150b1ba81b031a2b0a180))).map Grid.toRows)
private def box27823_11_gram57_run0 : Option (Grid 12) := box27823_11_gram57_run0Rows.map Grid.ofRows
private theorem box27823_11_gram57_run0_eq : (box27823_11_gram55_right.bind (run row27823Orientation.signs 21 0xa094a062a9814031a2b0a1b0ba40a09491b381b3b4939053a06253b143b160b150b1ba81b031a2b0a180)) = box27823_11_gram57_run0 := by decide +kernel

private theorem box27823_11_gram57_run : box27823_11_gram55_right.bind (run row27823Orientation.signs 21 0xa094a062a9814031a2b0a1b0ba40a09491b381b3b4939053a06253b143b160b150b1ba81b031a2b0a180) = box27823_11_gram57_run0 :=
  box27823_11_gram57_run0_eq

def box27823_11_gram57 : Tree 12 := .close 21 0xa094a062a9814031a2b0a1b0ba40a09491b381b3b4939053a06253b143b160b150b1ba81b031a2b0a180
private theorem box27823_11_gram57_checked : box27823_11_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram57_run (by decide +kernel)

def box27823_11_gram55 : Tree 12 := .split 38 0xa094ba81a981a180a184a062a2b084a0a062a2b0a062a2b0a094a062ba81a981a184849360b143918091a2819031403161b021b061b8a08698b382b391b381b380b3b25353b143b160b1b031 1 11 (96971622930429) box27823_11_gram56 box27823_11_gram57
private theorem box27823_11_gram55_checked : box27823_11_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram54_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram55_run box27823_11_gram55_left_eq box27823_11_gram55_right_eq box27823_11_gram56_checked box27823_11_gram57_checked

private def box27823_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram54_right.bind (run row27823Orientation.signs 3 0x98b3b39898b3))).map Grid.toRows)
private def box27823_11_gram58_run0 : Option (Grid 12) := box27823_11_gram58_run0Rows.map Grid.ofRows
private theorem box27823_11_gram58_run0_eq : (box27823_11_gram54_right.bind (run row27823Orientation.signs 3 0x98b3b39898b3)) = box27823_11_gram58_run0 := by decide +kernel

private theorem box27823_11_gram58_run : box27823_11_gram54_right.bind (run row27823Orientation.signs 3 0x98b3b39898b3) = box27823_11_gram58_run0 :=
  box27823_11_gram58_run0_eq

def box27823_11_gram58 : Tree 12 := .close 3 0x98b3b39898b3
private theorem box27823_11_gram58_checked : box27823_11_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram58_run (by decide +kernel)

def box27823_11_gram54 : Tree 12 := .split 6 0x321021b0a1b861b8b253b031 3 11 (-70571851921747) box27823_11_gram55 box27823_11_gram58
private theorem box27823_11_gram54_checked : box27823_11_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram48_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram54_run box27823_11_gram54_left_eq box27823_11_gram54_right_eq box27823_11_gram55_checked box27823_11_gram58_checked

def box27823_11_gram48 : Tree 12 := .split 0 0x0 1 11 (88771441826021) box27823_11_gram49 box27823_11_gram54
private theorem box27823_11_gram48_checked : box27823_11_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram48_run box27823_11_gram48_left_eq box27823_11_gram48_right_eq box27823_11_gram49_checked box27823_11_gram54_checked

def box27823_11_gram34 : Tree 12 := .split 2 0xa1b8b041 3 11 (-79587028225077) box27823_11_gram35 box27823_11_gram48
private theorem box27823_11_gram34_checked : box27823_11_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram26_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram34_run box27823_11_gram34_left_eq box27823_11_gram34_right_eq box27823_11_gram35_checked box27823_11_gram48_checked

def box27823_11_gram26 : Tree 12 := .split 0 0x0 1 11 (72371079617204) box27823_11_gram27 box27823_11_gram34
private theorem box27823_11_gram26_checked : box27823_11_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram26_run box27823_11_gram26_left_eq box27823_11_gram26_right_eq box27823_11_gram27_checked box27823_11_gram34_checked

private def box27823_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram25_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_11_gram59_run0 : Option (Grid 12) := box27823_11_gram59_run0Rows.map Grid.ofRows
private theorem box27823_11_gram59_run0_eq : (box27823_11_gram25_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_11_gram59_run0 := by decide +kernel

private theorem box27823_11_gram59_run : box27823_11_gram25_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_11_gram59_run0 :=
  box27823_11_gram59_run0_eq

def box27823_11_gram59 : Tree 12 := .close 1 0x98b3
private theorem box27823_11_gram59_checked : box27823_11_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram59_run (by decide +kernel)

def box27823_11_gram25 : Tree 12 := .split 0 0x0 3 11 (-61556675618417) box27823_11_gram26 box27823_11_gram59
private theorem box27823_11_gram25_checked : box27823_11_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram25_run box27823_11_gram25_left_eq box27823_11_gram25_right_eq box27823_11_gram26_checked box27823_11_gram59_checked

private def box27823_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram24_right.bind (run row27823Orientation.signs 8 0x7681a1b861b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_11_gram60_run0 : Option (Grid 12) := box27823_11_gram60_run0Rows.map Grid.ofRows
private theorem box27823_11_gram60_run0_eq : (box27823_11_gram24_right.bind (run row27823Orientation.signs 8 0x7681a1b861b871b584b1ba81b781b041)) = box27823_11_gram60_run0 := by decide +kernel

private theorem box27823_11_gram60_run : box27823_11_gram24_right.bind (run row27823Orientation.signs 8 0x7681a1b861b871b584b1ba81b781b041) = box27823_11_gram60_run0 :=
  box27823_11_gram60_run0_eq

private def box27823_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram60_run0 0 0 3 11 (-61556675618417) false).map Grid.toRows)
private def box27823_11_gram60_left : Option (Grid 12) := box27823_11_gram60_leftRows.map Grid.ofRows
private theorem box27823_11_gram60_left_eq : splitChild? row27823Orientation.signs box27823_11_gram60_run0 0 0 3 11 (-61556675618417) false = box27823_11_gram60_left := by decide +kernel

private def box27823_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram60_run0 0 0 3 11 (-61556675618417) true).map Grid.toRows)
private def box27823_11_gram60_right : Option (Grid 12) := box27823_11_gram60_rightRows.map Grid.ofRows
private theorem box27823_11_gram60_right_eq : splitChild? row27823Orientation.signs box27823_11_gram60_run0 0 0 3 11 (-61556675618417) true = box27823_11_gram60_right := by decide +kernel

private def box27823_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram60_left.bind (run row27823Orientation.signs 3 0x73b898b3b253))).map Grid.toRows)
private def box27823_11_gram61_run0 : Option (Grid 12) := box27823_11_gram61_run0Rows.map Grid.ofRows
private theorem box27823_11_gram61_run0_eq : (box27823_11_gram60_left.bind (run row27823Orientation.signs 3 0x73b898b3b253)) = box27823_11_gram61_run0 := by decide +kernel

private theorem box27823_11_gram61_run : box27823_11_gram60_left.bind (run row27823Orientation.signs 3 0x73b898b3b253) = box27823_11_gram61_run0 :=
  box27823_11_gram61_run0_eq

private def box27823_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram61_run0 0 0 1 11 (131978604064560) false).map Grid.toRows)
private def box27823_11_gram61_left : Option (Grid 12) := box27823_11_gram61_leftRows.map Grid.ofRows
private theorem box27823_11_gram61_left_eq : splitChild? row27823Orientation.signs box27823_11_gram61_run0 0 0 1 11 (131978604064560) false = box27823_11_gram61_left := by decide +kernel

private def box27823_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram61_run0 0 0 1 11 (131978604064560) true).map Grid.toRows)
private def box27823_11_gram61_right : Option (Grid 12) := box27823_11_gram61_rightRows.map Grid.ofRows
private theorem box27823_11_gram61_right_eq : splitChild? row27823Orientation.signs box27823_11_gram61_run0 0 0 1 11 (131978604064560) true = box27823_11_gram61_right := by decide +kernel

private def box27823_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram61_left.bind (run row27823Orientation.signs 8 0x3210a0412150a184849343b150b1b031))).map Grid.toRows)
private def box27823_11_gram62_run0 : Option (Grid 12) := box27823_11_gram62_run0Rows.map Grid.ofRows
private theorem box27823_11_gram62_run0_eq : (box27823_11_gram61_left.bind (run row27823Orientation.signs 8 0x3210a0412150a184849343b150b1b031)) = box27823_11_gram62_run0 := by decide +kernel

private theorem box27823_11_gram62_run : box27823_11_gram61_left.bind (run row27823Orientation.signs 8 0x3210a0412150a184849343b150b1b031) = box27823_11_gram62_run0 :=
  box27823_11_gram62_run0_eq

private def box27823_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram62_run0 0 0 3 11 (-79587028225077) false).map Grid.toRows)
private def box27823_11_gram62_left : Option (Grid 12) := box27823_11_gram62_leftRows.map Grid.ofRows
private theorem box27823_11_gram62_left_eq : splitChild? row27823Orientation.signs box27823_11_gram62_run0 0 0 3 11 (-79587028225077) false = box27823_11_gram62_left := by decide +kernel

private def box27823_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram62_run0 0 0 3 11 (-79587028225077) true).map Grid.toRows)
private def box27823_11_gram62_right : Option (Grid 12) := box27823_11_gram62_rightRows.map Grid.ofRows
private theorem box27823_11_gram62_right_eq : splitChild? row27823Orientation.signs box27823_11_gram62_run0 0 0 3 11 (-79587028225077) true = box27823_11_gram62_right := by decide +kernel

private def box27823_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram62_left.bind (run row27823Orientation.signs 32 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a06276322130321021a7a27660b4763280912130321063b964a821a7a184a2b38493a981968140313250215073b8a3b498b391b380b3b493b25363b143b150b1b031))).map Grid.toRows)
private def box27823_11_gram63_run0 : Option (Grid 12) := box27823_11_gram63_run0Rows.map Grid.ofRows
private theorem box27823_11_gram63_run0_eq : (box27823_11_gram62_left.bind (run row27823Orientation.signs 32 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a06276322130321021a7a27660b4763280912130321063b964a821a7a184a2b38493a981968140313250215073b8a3b498b391b380b3b493b25363b143b150b1b031)) = box27823_11_gram63_run0 := by decide +kernel

private def box27823_11_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram63_run0.bind (run row27823Orientation.signs 27 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a062))).map Grid.toRows)
private def box27823_11_gram63_run32 : Option (Grid 12) := box27823_11_gram63_run32Rows.map Grid.ofRows
private theorem box27823_11_gram63_run32_eq : (box27823_11_gram63_run0.bind (run row27823Orientation.signs 27 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a062)) = box27823_11_gram63_run32 := by decide +kernel

private theorem box27823_11_gram63_run : box27823_11_gram62_left.bind (run row27823Orientation.signs 59 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a06276322130321021a7a27660b4763280912130321063b964a821a7a184a2b38493a981968140313250215073b8a3b498b391b380b3b493b25363b143b150b1b031) = box27823_11_gram63_run32 :=
  run_from_eq row27823Orientation.signs 32 27 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a06276322130321021a7a27660b4763280912130321063b964a821a7a184a2b38493a981968140313250215073b8a3b498b391b380b3b493b25363b143b150b1b031 box27823_11_gram63_run0_eq (box27823_11_gram63_run32_eq)

def box27823_11_gram63 : Tree 12 := .close 59 0x80b4b0a480a4a094a9b3b4938493908380a2a372a06284b143b1a2b0b4a0321082a6a27660b4b0a4a094a9b382b3b2a39083a372a06276322130321021a7a27660b4763280912130321063b964a821a7a184a2b38493a981968140313250215073b8a3b498b391b380b3b493b25363b143b150b1b031
private theorem box27823_11_gram63_checked : box27823_11_gram63.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram63_run (by decide +kernel)

private def box27823_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram62_right.bind (run row27823Orientation.signs 6 0x9681a28163b898b382b391b3))).map Grid.toRows)
private def box27823_11_gram64_run0 : Option (Grid 12) := box27823_11_gram64_run0Rows.map Grid.ofRows
private theorem box27823_11_gram64_run0_eq : (box27823_11_gram62_right.bind (run row27823Orientation.signs 6 0x9681a28163b898b382b391b3)) = box27823_11_gram64_run0 := by decide +kernel

private theorem box27823_11_gram64_run : box27823_11_gram62_right.bind (run row27823Orientation.signs 6 0x9681a28163b898b382b391b3) = box27823_11_gram64_run0 :=
  box27823_11_gram64_run0_eq

private def box27823_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram64_run0 0 0 1 11 (118575204049699) false).map Grid.toRows)
private def box27823_11_gram64_left : Option (Grid 12) := box27823_11_gram64_leftRows.map Grid.ofRows
private theorem box27823_11_gram64_left_eq : splitChild? row27823Orientation.signs box27823_11_gram64_run0 0 0 1 11 (118575204049699) false = box27823_11_gram64_left := by decide +kernel

private def box27823_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_11_gram64_run0 0 0 1 11 (118575204049699) true).map Grid.toRows)
private def box27823_11_gram64_right : Option (Grid 12) := box27823_11_gram64_rightRows.map Grid.ofRows
private theorem box27823_11_gram64_right_eq : splitChild? row27823Orientation.signs box27823_11_gram64_run0 0 0 1 11 (118575204049699) true = box27823_11_gram64_right := by decide +kernel

private def box27823_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram64_left.bind (run row27823Orientation.signs 32 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3a372637221303210a2b3a3722130b210321021a7a2b3321021a7a5b3a2b392539140321021a7a2b3403132502150a3b4a1848493b25353b143b150b1b481b031))).map Grid.toRows)
private def box27823_11_gram65_run0 : Option (Grid 12) := box27823_11_gram65_run0Rows.map Grid.ofRows
private theorem box27823_11_gram65_run0_eq : (box27823_11_gram64_left.bind (run row27823Orientation.signs 32 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3a372637221303210a2b3a3722130b210321021a7a2b3321021a7a5b3a2b392539140321021a7a2b3403132502150a3b4a1848493b25353b143b150b1b481b031)) = box27823_11_gram65_run0 := by decide +kernel

private def box27823_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram65_run0.bind (run row27823Orientation.signs 32 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3))).map Grid.toRows)
private def box27823_11_gram65_run32 : Option (Grid 12) := box27823_11_gram65_run32Rows.map Grid.ofRows
private theorem box27823_11_gram65_run32_eq : (box27823_11_gram65_run0.bind (run row27823Orientation.signs 32 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3)) = box27823_11_gram65_run32 := by decide +kernel

private theorem box27823_11_gram65_run : box27823_11_gram64_left.bind (run row27823Orientation.signs 64 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3a372637221303210a2b3a3722130b210321021a7a2b3321021a7a5b3a2b392539140321021a7a2b3403132502150a3b4a1848493b25353b143b150b1b481b031) = box27823_11_gram65_run32 :=
  run_from_eq row27823Orientation.signs 32 32 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3a372637221303210a2b3a3722130b210321021a7a2b3321021a7a5b3a2b392539140321021a7a2b3403132502150a3b4a1848493b25353b143b150b1b481b031 box27823_11_gram65_run0_eq (box27823_11_gram65_run32_eq)

def box27823_11_gram65 : Tree 12 := .close 64 0x21b661b565322190321092b652b621b661b5b2a3a3626532321052a7a532219052a792b6a2b3b2a36372a362a5323210219092b6a2b3b2a36372a3623210a2b3a372637221303210a2b3a3722130b210321021a7a2b3321021a7a5b3a2b392539140321021a7a2b3403132502150a3b4a1848493b25353b143b150b1b481b031
private theorem box27823_11_gram65_checked : box27823_11_gram65.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box27823_11_gram65_run (by decide +kernel)

private def box27823_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram64_right.bind (run row27823Orientation.signs 23 0x80a4a094a06260b18091a9814031a2b061b881b4a0b4a18491b380b38493a06284b143b160b1ba81b481b041b031))).map Grid.toRows)
private def box27823_11_gram66_run0 : Option (Grid 12) := box27823_11_gram66_run0Rows.map Grid.ofRows
private theorem box27823_11_gram66_run0_eq : (box27823_11_gram64_right.bind (run row27823Orientation.signs 23 0x80a4a094a06260b18091a9814031a2b061b881b4a0b4a18491b380b38493a06284b143b160b1ba81b481b041b031)) = box27823_11_gram66_run0 := by decide +kernel

private theorem box27823_11_gram66_run : box27823_11_gram64_right.bind (run row27823Orientation.signs 23 0x80a4a094a06260b18091a9814031a2b061b881b4a0b4a18491b380b38493a06284b143b160b1ba81b481b041b031) = box27823_11_gram66_run0 :=
  box27823_11_gram66_run0_eq

def box27823_11_gram66 : Tree 12 := .close 23 0x80a4a094a06260b18091a9814031a2b061b881b4a0b4a18491b380b38493a06284b143b160b1ba81b481b041b031
private theorem box27823_11_gram66_checked : box27823_11_gram66.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram66_run (by decide +kernel)

def box27823_11_gram64 : Tree 12 := .split 6 0x9681a28163b898b382b391b3 1 11 (118575204049699) box27823_11_gram65 box27823_11_gram66
private theorem box27823_11_gram64_checked : box27823_11_gram64.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram62_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram64_run box27823_11_gram64_left_eq box27823_11_gram64_right_eq box27823_11_gram65_checked box27823_11_gram66_checked

def box27823_11_gram62 : Tree 12 := .split 8 0x3210a0412150a184849343b150b1b031 3 11 (-79587028225077) box27823_11_gram63 box27823_11_gram64
private theorem box27823_11_gram62_checked : box27823_11_gram62.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram62_run box27823_11_gram62_left_eq box27823_11_gram62_right_eq box27823_11_gram63_checked box27823_11_gram64_checked

private def box27823_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram61_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_11_gram67_run0 : Option (Grid 12) := box27823_11_gram67_run0Rows.map Grid.ofRows
private theorem box27823_11_gram67_run0_eq : (box27823_11_gram61_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_11_gram67_run0 := by decide +kernel

private theorem box27823_11_gram67_run : box27823_11_gram61_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_11_gram67_run0 :=
  box27823_11_gram67_run0_eq

def box27823_11_gram67 : Tree 12 := .close 1 0x43b1
private theorem box27823_11_gram67_checked : box27823_11_gram67.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram67_run (by decide +kernel)

def box27823_11_gram61 : Tree 12 := .split 3 0x73b898b3b253 1 11 (131978604064560) box27823_11_gram62 box27823_11_gram67
private theorem box27823_11_gram61_checked : box27823_11_gram61.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27823_11_gram61_run box27823_11_gram61_left_eq box27823_11_gram61_right_eq box27823_11_gram62_checked box27823_11_gram67_checked

private def box27823_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_11_gram60_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_11_gram68_run0 : Option (Grid 12) := box27823_11_gram68_run0Rows.map Grid.ofRows
private theorem box27823_11_gram68_run0_eq : (box27823_11_gram60_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_11_gram68_run0 := by decide +kernel

private theorem box27823_11_gram68_run : box27823_11_gram60_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_11_gram68_run0 :=
  box27823_11_gram68_run0_eq

def box27823_11_gram68 : Tree 12 := .close 1 0x98b3
private theorem box27823_11_gram68_checked : box27823_11_gram68.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box27823_11_gram68_run (by decide +kernel)

def box27823_11_gram60 : Tree 12 := .split 8 0x7681a1b861b871b584b1ba81b781b041 3 11 (-61556675618417) box27823_11_gram61 box27823_11_gram68
private theorem box27823_11_gram60_checked : box27823_11_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram60_run box27823_11_gram60_left_eq box27823_11_gram60_right_eq box27823_11_gram61_checked box27823_11_gram68_checked

def box27823_11_gram24 : Tree 12 := .split 1 0xa3b8 1 11 (105171804034838) box27823_11_gram25 box27823_11_gram60
theorem box27823_11_gram24_checked : box27823_11_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_11_gram24_run box27823_11_gram24_left_eq box27823_11_gram24_right_eq box27823_11_gram25_checked box27823_11_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
