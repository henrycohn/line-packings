module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box26.Bounds

/-! # Gram checks for row 19941 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_26_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram69_right.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_26_gram99_run0 : Option (Grid 12) := box19941_26_gram99_run0Rows.map Grid.ofRows
private theorem box19941_26_gram99_run0_eq : (box19941_26_gram69_right.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_26_gram99_run0 := by decide +kernel

private theorem box19941_26_gram99_run : box19941_26_gram69_right.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_26_gram99_run0 :=
  box19941_26_gram99_run0_eq

private def box19941_26_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram99_run0 0 0 3 11 (-129547090978454) false).map Grid.toRows)
private def box19941_26_gram99_left : Option (Grid 12) := box19941_26_gram99_leftRows.map Grid.ofRows
private theorem box19941_26_gram99_left_eq : splitChild? row19941Orientation.signs box19941_26_gram99_run0 0 0 3 11 (-129547090978454) false = box19941_26_gram99_left := by decide +kernel

private def box19941_26_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram99_run0 0 0 3 11 (-129547090978454) true).map Grid.toRows)
private def box19941_26_gram99_right : Option (Grid 12) := box19941_26_gram99_rightRows.map Grid.ofRows
private theorem box19941_26_gram99_right_eq : splitChild? row19941Orientation.signs box19941_26_gram99_run0 0 0 3 11 (-129547090978454) true = box19941_26_gram99_right := by decide +kernel

private def box19941_26_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram99_left.bind (run row19941Orientation.signs 6 0x71838173b073708187b381b3))).map Grid.toRows)
private def box19941_26_gram100_run0 : Option (Grid 12) := box19941_26_gram100_run0Rows.map Grid.ofRows
private theorem box19941_26_gram100_run0_eq : (box19941_26_gram99_left.bind (run row19941Orientation.signs 6 0x71838173b073708187b381b3)) = box19941_26_gram100_run0 := by decide +kernel

private theorem box19941_26_gram100_run : box19941_26_gram99_left.bind (run row19941Orientation.signs 6 0x71838173b073708187b381b3) = box19941_26_gram100_run0 :=
  box19941_26_gram100_run0_eq

private def box19941_26_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram100_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram100_left : Option (Grid 12) := box19941_26_gram100_leftRows.map Grid.ofRows
private theorem box19941_26_gram100_left_eq : splitChild? row19941Orientation.signs box19941_26_gram100_run0 0 0 1 11 (61637225061036) false = box19941_26_gram100_left := by decide +kernel

private def box19941_26_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram100_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram100_right : Option (Grid 12) := box19941_26_gram100_rightRows.map Grid.ofRows
private theorem box19941_26_gram100_right_eq : splitChild? row19941Orientation.signs box19941_26_gram100_run0 0 0 1 11 (61637225061036) true = box19941_26_gram100_right := by decide +kernel

private def box19941_26_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram100_left.bind (run row19941Orientation.signs 11 0x65326571612071ba63b8a1b4605250b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram101_run0 : Option (Grid 12) := box19941_26_gram101_run0Rows.map Grid.ofRows
private theorem box19941_26_gram101_run0_eq : (box19941_26_gram100_left.bind (run row19941Orientation.signs 11 0x65326571612071ba63b8a1b4605250b1b671b731b031)) = box19941_26_gram101_run0 := by decide +kernel

private theorem box19941_26_gram101_run : box19941_26_gram100_left.bind (run row19941Orientation.signs 11 0x65326571612071ba63b8a1b4605250b1b671b731b031) = box19941_26_gram101_run0 :=
  box19941_26_gram101_run0_eq

private def box19941_26_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram101_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram101_left : Option (Grid 12) := box19941_26_gram101_leftRows.map Grid.ofRows
private theorem box19941_26_gram101_left_eq : splitChild? row19941Orientation.signs box19941_26_gram101_run0 0 0 4 11 (61637225061036) false = box19941_26_gram101_left := by decide +kernel

private def box19941_26_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram101_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram101_right : Option (Grid 12) := box19941_26_gram101_rightRows.map Grid.ofRows
private theorem box19941_26_gram101_right_eq : splitChild? row19941Orientation.signs box19941_26_gram101_run0 0 0 4 11 (61637225061036) true = box19941_26_gram101_right := by decide +kernel

private def box19941_26_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram101_left.bind (run row19941Orientation.signs 1 0x7031))).map Grid.toRows)
private def box19941_26_gram102_run0 : Option (Grid 12) := box19941_26_gram102_run0Rows.map Grid.ofRows
private theorem box19941_26_gram102_run0_eq : (box19941_26_gram101_left.bind (run row19941Orientation.signs 1 0x7031)) = box19941_26_gram102_run0 := by decide +kernel

private theorem box19941_26_gram102_run : box19941_26_gram101_left.bind (run row19941Orientation.signs 1 0x7031) = box19941_26_gram102_run0 :=
  box19941_26_gram102_run0_eq

private def box19941_26_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram102_run0 0 0 1 11 (55978069567918) false).map Grid.toRows)
private def box19941_26_gram102_left : Option (Grid 12) := box19941_26_gram102_leftRows.map Grid.ofRows
private theorem box19941_26_gram102_left_eq : splitChild? row19941Orientation.signs box19941_26_gram102_run0 0 0 1 11 (55978069567918) false = box19941_26_gram102_left := by decide +kernel

private def box19941_26_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram102_run0 0 0 1 11 (55978069567918) true).map Grid.toRows)
private def box19941_26_gram102_right : Option (Grid 12) := box19941_26_gram102_rightRows.map Grid.ofRows
private theorem box19941_26_gram102_right_eq : splitChild? row19941Orientation.signs box19941_26_gram102_run0 0 0 1 11 (55978069567918) true = box19941_26_gram102_right := by decide +kernel

private def box19941_26_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram102_left.bind (run row19941Orientation.signs 32 0x8130809480b390626052653240b1b05184b081b0b054924350629041637042b5b26560b49384918464b143b1b671703184b061b0431071baa1b4b652605254b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram103_run0 : Option (Grid 12) := box19941_26_gram103_run0Rows.map Grid.ofRows
private theorem box19941_26_gram103_run0_eq : (box19941_26_gram102_left.bind (run row19941Orientation.signs 32 0x8130809480b390626052653240b1b05184b081b0b054924350629041637042b5b26560b49384918464b143b1b671703184b061b0431071baa1b4b652605254b150b140b1b671b251b731b031)) = box19941_26_gram103_run0 := by decide +kernel

private def box19941_26_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram103_run0.bind (run row19941Orientation.signs 6 0x8130809480b3906260526532))).map Grid.toRows)
private def box19941_26_gram103_run32 : Option (Grid 12) := box19941_26_gram103_run32Rows.map Grid.ofRows
private theorem box19941_26_gram103_run32_eq : (box19941_26_gram103_run0.bind (run row19941Orientation.signs 6 0x8130809480b3906260526532)) = box19941_26_gram103_run32 := by decide +kernel

private theorem box19941_26_gram103_run : box19941_26_gram102_left.bind (run row19941Orientation.signs 38 0x8130809480b390626052653240b1b05184b081b0b054924350629041637042b5b26560b49384918464b143b1b671703184b061b0431071baa1b4b652605254b150b140b1b671b251b731b031) = box19941_26_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8130809480b390626052653240b1b05184b081b0b054924350629041637042b5b26560b49384918464b143b1b671703184b061b0431071baa1b4b652605254b150b140b1b671b251b731b031 box19941_26_gram103_run0_eq (box19941_26_gram103_run32_eq)

def box19941_26_gram103 : Tree 12 := .close 38 0x8130809480b390626052653240b1b05184b081b0b054924350629041637042b5b26560b49384918464b143b1b671703184b061b0431071baa1b4b652605254b150b140b1b671b251b731b031
private theorem box19941_26_gram103_checked : box19941_26_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram102_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram103_run (by decide +kernel)

private def box19941_26_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram102_right.bind (run row19941Orientation.signs 22 0x612061b460b4605250b140b1b671703164b0612071baa1b460b4b073b652605254b150b140b1b671b251b731))).map Grid.toRows)
private def box19941_26_gram104_run0 : Option (Grid 12) := box19941_26_gram104_run0Rows.map Grid.ofRows
private theorem box19941_26_gram104_run0_eq : (box19941_26_gram102_right.bind (run row19941Orientation.signs 22 0x612061b460b4605250b140b1b671703164b0612071baa1b460b4b073b652605254b150b140b1b671b251b731)) = box19941_26_gram104_run0 := by decide +kernel

private theorem box19941_26_gram104_run : box19941_26_gram102_right.bind (run row19941Orientation.signs 22 0x612061b460b4605250b140b1b671703164b0612071baa1b460b4b073b652605254b150b140b1b671b251b731) = box19941_26_gram104_run0 :=
  box19941_26_gram104_run0_eq

private def box19941_26_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram104_run0 0 0 3 11 (-135206246471572) false).map Grid.toRows)
private def box19941_26_gram104_left : Option (Grid 12) := box19941_26_gram104_leftRows.map Grid.ofRows
private theorem box19941_26_gram104_left_eq : splitChild? row19941Orientation.signs box19941_26_gram104_run0 0 0 3 11 (-135206246471572) false = box19941_26_gram104_left := by decide +kernel

private def box19941_26_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram104_run0 0 0 3 11 (-135206246471572) true).map Grid.toRows)
private def box19941_26_gram104_right : Option (Grid 12) := box19941_26_gram104_rightRows.map Grid.ofRows
private theorem box19941_26_gram104_right_eq : splitChild? row19941Orientation.signs box19941_26_gram104_run0 0 0 3 11 (-135206246471572) true = box19941_26_gram104_right := by decide +kernel

private def box19941_26_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram104_left.bind (run row19941Orientation.signs 26 0x80949062927197617261612061b460b491849781b67184b064b021306120321087b381b380b3b073215353b140b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram105_run0 : Option (Grid 12) := box19941_26_gram105_run0Rows.map Grid.ofRows
private theorem box19941_26_gram105_run0_eq : (box19941_26_gram104_left.bind (run row19941Orientation.signs 26 0x80949062927197617261612061b460b491849781b67184b064b021306120321087b381b380b3b073215353b140b1b671b731b031)) = box19941_26_gram105_run0 := by decide +kernel

private theorem box19941_26_gram105_run : box19941_26_gram104_left.bind (run row19941Orientation.signs 26 0x80949062927197617261612061b460b491849781b67184b064b021306120321087b381b380b3b073215353b140b1b671b731b031) = box19941_26_gram105_run0 :=
  box19941_26_gram105_run0_eq

def box19941_26_gram105 : Tree 12 := .close 26 0x80949062927197617261612061b460b491849781b67184b064b021306120321087b381b380b3b073215353b140b1b671b731b031
private theorem box19941_26_gram105_checked : box19941_26_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram104_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram105_run (by decide +kernel)

private def box19941_26_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram104_right.bind (run row19941Orientation.signs 15 0x60526540642042b5b26560b450626052653260b150b140b1b671b0316370))).map Grid.toRows)
private def box19941_26_gram106_run0 : Option (Grid 12) := box19941_26_gram106_run0Rows.map Grid.ofRows
private theorem box19941_26_gram106_run0_eq : (box19941_26_gram104_right.bind (run row19941Orientation.signs 15 0x60526540642042b5b26560b450626052653260b150b140b1b671b0316370)) = box19941_26_gram106_run0 := by decide +kernel

private theorem box19941_26_gram106_run : box19941_26_gram104_right.bind (run row19941Orientation.signs 15 0x60526540642042b5b26560b450626052653260b150b140b1b671b0316370) = box19941_26_gram106_run0 :=
  box19941_26_gram106_run0_eq

def box19941_26_gram106 : Tree 12 := .close 15 0x60526540642042b5b26560b450626052653260b150b140b1b671b0316370
private theorem box19941_26_gram106_checked : box19941_26_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram104_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram106_run (by decide +kernel)

def box19941_26_gram104 : Tree 12 := .split 22 0x612061b460b4605250b140b1b671703164b0612071baa1b460b4b073b652605254b150b140b1b671b251b731 3 11 (-135206246471572) box19941_26_gram105 box19941_26_gram106
private theorem box19941_26_gram104_checked : box19941_26_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram102_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram104_run box19941_26_gram104_left_eq box19941_26_gram104_right_eq box19941_26_gram105_checked box19941_26_gram106_checked

def box19941_26_gram102 : Tree 12 := .split 1 0x7031 1 11 (55978069567918) box19941_26_gram103 box19941_26_gram104
private theorem box19941_26_gram102_checked : box19941_26_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram102_run box19941_26_gram102_left_eq box19941_26_gram102_right_eq box19941_26_gram103_checked box19941_26_gram104_checked

private def box19941_26_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram101_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_26_gram107_run0 : Option (Grid 12) := box19941_26_gram107_run0Rows.map Grid.ofRows
private theorem box19941_26_gram107_run0_eq : (box19941_26_gram101_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4)) = box19941_26_gram107_run0 := by decide +kernel

private theorem box19941_26_gram107_run : box19941_26_gram101_right.bind (run row19941Orientation.signs 7 0xb7a474b1b7a1b74174ba71baa1b4) = box19941_26_gram107_run0 :=
  box19941_26_gram107_run0_eq

def box19941_26_gram107 : Tree 12 := .close 7 0xb7a474b1b7a1b74174ba71baa1b4
private theorem box19941_26_gram107_checked : box19941_26_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram107_run (by decide +kernel)

def box19941_26_gram101 : Tree 12 := .split 11 0x65326571612071ba63b8a1b4605250b1b671b731b031 4 11 (61637225061036) box19941_26_gram102 box19941_26_gram107
private theorem box19941_26_gram101_checked : box19941_26_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram100_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram101_run box19941_26_gram101_left_eq box19941_26_gram101_right_eq box19941_26_gram102_checked box19941_26_gram107_checked

private def box19941_26_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram100_right.bind (run row19941Orientation.signs 13 0x605250b174ba87b381b3b07365b2b65270b1b671b251b731b031))).map Grid.toRows)
private def box19941_26_gram108_run0 : Option (Grid 12) := box19941_26_gram108_run0Rows.map Grid.ofRows
private theorem box19941_26_gram108_run0_eq : (box19941_26_gram100_right.bind (run row19941Orientation.signs 13 0x605250b174ba87b381b3b07365b2b65270b1b671b251b731b031)) = box19941_26_gram108_run0 := by decide +kernel

private theorem box19941_26_gram108_run : box19941_26_gram100_right.bind (run row19941Orientation.signs 13 0x605250b174ba87b381b3b07365b2b65270b1b671b251b731b031) = box19941_26_gram108_run0 :=
  box19941_26_gram108_run0_eq

private def box19941_26_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram108_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram108_left : Option (Grid 12) := box19941_26_gram108_leftRows.map Grid.ofRows
private theorem box19941_26_gram108_left_eq : splitChild? row19941Orientation.signs box19941_26_gram108_run0 0 0 4 11 (61637225061036) false = box19941_26_gram108_left := by decide +kernel

private def box19941_26_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram108_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram108_right : Option (Grid 12) := box19941_26_gram108_rightRows.map Grid.ofRows
private theorem box19941_26_gram108_right_eq : splitChild? row19941Orientation.signs box19941_26_gram108_run0 0 0 4 11 (61637225061036) true = box19941_26_gram108_right := by decide +kernel

private def box19941_26_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram108_left.bind (run row19941Orientation.signs 32 0xb6a7a6b1b6a761b4a6b164b1b6a761b4a6b1b6719041612060b49184b67184b063706120b6a760b48073a6b164b19781b6717031612071baa1b461b460b464b143b140b1))).map Grid.toRows)
private def box19941_26_gram109_run0 : Option (Grid 12) := box19941_26_gram109_run0Rows.map Grid.ofRows
private theorem box19941_26_gram109_run0_eq : (box19941_26_gram108_left.bind (run row19941Orientation.signs 32 0xb6a7a6b1b6a761b4a6b164b1b6a761b4a6b1b6719041612060b49184b67184b063706120b6a760b48073a6b164b19781b6717031612071baa1b461b460b464b143b140b1)) = box19941_26_gram109_run0 := by decide +kernel

private def box19941_26_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram109_run0.bind (run row19941Orientation.signs 2 0xb6a7a6b1))).map Grid.toRows)
private def box19941_26_gram109_run32 : Option (Grid 12) := box19941_26_gram109_run32Rows.map Grid.ofRows
private theorem box19941_26_gram109_run32_eq : (box19941_26_gram109_run0.bind (run row19941Orientation.signs 2 0xb6a7a6b1)) = box19941_26_gram109_run32 := by decide +kernel

private theorem box19941_26_gram109_run : box19941_26_gram108_left.bind (run row19941Orientation.signs 34 0xb6a7a6b1b6a761b4a6b164b1b6a761b4a6b1b6719041612060b49184b67184b063706120b6a760b48073a6b164b19781b6717031612071baa1b461b460b464b143b140b1) = box19941_26_gram109_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb6a7a6b1b6a761b4a6b164b1b6a761b4a6b1b6719041612060b49184b67184b063706120b6a760b48073a6b164b19781b6717031612071baa1b461b460b464b143b140b1 box19941_26_gram109_run0_eq (box19941_26_gram109_run32_eq)

private def box19941_26_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram109_run32 0 0 1 11 (67296380554154) false).map Grid.toRows)
private def box19941_26_gram109_left : Option (Grid 12) := box19941_26_gram109_leftRows.map Grid.ofRows
private theorem box19941_26_gram109_left_eq : splitChild? row19941Orientation.signs box19941_26_gram109_run32 0 0 1 11 (67296380554154) false = box19941_26_gram109_left := by decide +kernel

private def box19941_26_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram109_run32 0 0 1 11 (67296380554154) true).map Grid.toRows)
private def box19941_26_gram109_right : Option (Grid 12) := box19941_26_gram109_rightRows.map Grid.ofRows
private theorem box19941_26_gram109_right_eq : splitChild? row19941Orientation.signs box19941_26_gram109_run32 0 0 1 11 (67296380554154) true = box19941_26_gram109_right := by decide +kernel

private def box19941_26_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram109_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b25184b0b980b94021303210b26560b49184807321539062605292b150b1b671b251703184b0b94021306120321071ba9076b265a1b460b4908487b3b07321536052653253b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram110_run0 : Option (Grid 12) := box19941_26_gram110_run0Rows.map Grid.ofRows
private theorem box19941_26_gram110_run0_eq : (box19941_26_gram109_left.bind (run row19941Orientation.signs 32 0x81308094906292b1b25184b0b980b94021303210b26560b49184807321539062605292b150b1b671b251703184b0b94021306120321071ba9076b265a1b460b4908487b3b07321536052653253b150b140b1b671b731b031)) = box19941_26_gram110_run0 := by decide +kernel

private def box19941_26_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram110_run0.bind (run row19941Orientation.signs 12 0x81308094906292b1b25184b0b980b94021303210b26560b4))).map Grid.toRows)
private def box19941_26_gram110_run32 : Option (Grid 12) := box19941_26_gram110_run32Rows.map Grid.ofRows
private theorem box19941_26_gram110_run32_eq : (box19941_26_gram110_run0.bind (run row19941Orientation.signs 12 0x81308094906292b1b25184b0b980b94021303210b26560b4)) = box19941_26_gram110_run32 := by decide +kernel

private theorem box19941_26_gram110_run : box19941_26_gram109_left.bind (run row19941Orientation.signs 44 0x81308094906292b1b25184b0b980b94021303210b26560b49184807321539062605292b150b1b671b251703184b0b94021306120321071ba9076b265a1b460b4908487b3b07321536052653253b150b140b1b671b731b031) = box19941_26_gram110_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x81308094906292b1b25184b0b980b94021303210b26560b49184807321539062605292b150b1b671b251703184b0b94021306120321071ba9076b265a1b460b4908487b3b07321536052653253b150b140b1b671b731b031 box19941_26_gram110_run0_eq (box19941_26_gram110_run32_eq)

def box19941_26_gram110 : Tree 12 := .close 44 0x81308094906292b1b25184b0b980b94021303210b26560b49184807321539062605292b150b1b671b251703184b0b94021306120321071ba9076b265a1b460b4908487b3b07321536052653253b150b140b1b671b731b031
private theorem box19941_26_gram110_checked : box19941_26_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram109_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram110_run (by decide +kernel)

private def box19941_26_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram109_right.bind (run row19941Orientation.signs 32 0xb8418490813080949084817380739062605292b150b140b1b251703184b02130321071bab265a1b460b49184b97487b381b380b3b0732153653274b164b163b153b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_26_gram111_run0 : Option (Grid 12) := box19941_26_gram111_run0Rows.map Grid.ofRows
private theorem box19941_26_gram111_run0_eq : (box19941_26_gram109_right.bind (run row19941Orientation.signs 32 0xb8418490813080949084817380739062605292b150b140b1b251703184b02130321071bab265a1b460b49184b97487b381b380b3b0732153653274b164b163b153b140b1b671b341b731b031)) = box19941_26_gram111_run0 := by decide +kernel

private def box19941_26_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram111_run0.bind (run row19941Orientation.signs 6 0xb84184908130809490848173))).map Grid.toRows)
private def box19941_26_gram111_run32 : Option (Grid 12) := box19941_26_gram111_run32Rows.map Grid.ofRows
private theorem box19941_26_gram111_run32_eq : (box19941_26_gram111_run0.bind (run row19941Orientation.signs 6 0xb84184908130809490848173)) = box19941_26_gram111_run32 := by decide +kernel

private theorem box19941_26_gram111_run : box19941_26_gram109_right.bind (run row19941Orientation.signs 38 0xb8418490813080949084817380739062605292b150b140b1b251703184b02130321071bab265a1b460b49184b97487b381b380b3b0732153653274b164b163b153b140b1b671b341b731b031) = box19941_26_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0xb8418490813080949084817380739062605292b150b140b1b251703184b02130321071bab265a1b460b49184b97487b381b380b3b0732153653274b164b163b153b140b1b671b341b731b031 box19941_26_gram111_run0_eq (box19941_26_gram111_run32_eq)

def box19941_26_gram111 : Tree 12 := .close 38 0xb8418490813080949084817380739062605292b150b140b1b251703184b02130321071bab265a1b460b49184b97487b381b380b3b0732153653274b164b163b153b140b1b671b341b731b031
private theorem box19941_26_gram111_checked : box19941_26_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram111_run (by decide +kernel)

def box19941_26_gram109 : Tree 12 := .split 34 0xb6a7a6b1b6a761b4a6b164b1b6a761b4a6b1b6719041612060b49184b67184b063706120b6a760b48073a6b164b19781b6717031612071baa1b461b460b464b143b140b1 1 11 (67296380554154) box19941_26_gram110 box19941_26_gram111
private theorem box19941_26_gram109_checked : box19941_26_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram108_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram109_run box19941_26_gram109_left_eq box19941_26_gram109_right_eq box19941_26_gram110_checked box19941_26_gram111_checked

private def box19941_26_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram108_right.bind (run row19941Orientation.signs 4 0xba71b7a171baa1b4))).map Grid.toRows)
private def box19941_26_gram112_run0 : Option (Grid 12) := box19941_26_gram112_run0Rows.map Grid.ofRows
private theorem box19941_26_gram112_run0_eq : (box19941_26_gram108_right.bind (run row19941Orientation.signs 4 0xba71b7a171baa1b4)) = box19941_26_gram112_run0 := by decide +kernel

private theorem box19941_26_gram112_run : box19941_26_gram108_right.bind (run row19941Orientation.signs 4 0xba71b7a171baa1b4) = box19941_26_gram112_run0 :=
  box19941_26_gram112_run0_eq

def box19941_26_gram112 : Tree 12 := .close 4 0xba71b7a171baa1b4
private theorem box19941_26_gram112_checked : box19941_26_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram108_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram112_run (by decide +kernel)

def box19941_26_gram108 : Tree 12 := .split 13 0x605250b174ba87b381b3b07365b2b65270b1b671b251b731b031 4 11 (61637225061036) box19941_26_gram109 box19941_26_gram112
private theorem box19941_26_gram108_checked : box19941_26_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram108_run box19941_26_gram108_left_eq box19941_26_gram108_right_eq box19941_26_gram109_checked box19941_26_gram112_checked

def box19941_26_gram100 : Tree 12 := .split 6 0x71838173b073708187b381b3 1 11 (61637225061036) box19941_26_gram101 box19941_26_gram108
private theorem box19941_26_gram100_checked : box19941_26_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram99_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram100_run box19941_26_gram100_left_eq box19941_26_gram100_right_eq box19941_26_gram101_checked box19941_26_gram108_checked

private def box19941_26_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram99_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3))).map Grid.toRows)
private def box19941_26_gram113_run0 : Option (Grid 12) := box19941_26_gram113_run0Rows.map Grid.ofRows
private theorem box19941_26_gram113_run0_eq : (box19941_26_gram99_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3)) = box19941_26_gram113_run0 := by decide +kernel

private theorem box19941_26_gram113_run : box19941_26_gram99_right.bind (run row19941Orientation.signs 4 0xb073708187b381b3) = box19941_26_gram113_run0 :=
  box19941_26_gram113_run0_eq

private def box19941_26_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram113_run0 0 0 1 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram113_left : Option (Grid 12) := box19941_26_gram113_leftRows.map Grid.ofRows
private theorem box19941_26_gram113_left_eq : splitChild? row19941Orientation.signs box19941_26_gram113_run0 0 0 1 11 (61637225061036) false = box19941_26_gram113_left := by decide +kernel

private def box19941_26_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram113_run0 0 0 1 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram113_right : Option (Grid 12) := box19941_26_gram113_rightRows.map Grid.ofRows
private theorem box19941_26_gram113_right_eq : splitChild? row19941Orientation.signs box19941_26_gram113_run0 0 0 1 11 (61637225061036) true = box19941_26_gram113_right := by decide +kernel

private def box19941_26_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram113_left.bind (run row19941Orientation.signs 32 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b65260526532b6716351b251803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_26_gram114_run0 : Option (Grid 12) := box19941_26_gram114_run0Rows.map Grid.ofRows
private theorem box19941_26_gram114_run0_eq : (box19941_26_gram113_left.bind (run row19941Orientation.signs 32 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b65260526532b6716351b251803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031)) = box19941_26_gram114_run0 := by decide +kernel

private def box19941_26_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram114_run0.bind (run row19941Orientation.signs 25 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b6526052))).map Grid.toRows)
private def box19941_26_gram114_run32 : Option (Grid 12) := box19941_26_gram114_run32Rows.map Grid.ofRows
private theorem box19941_26_gram114_run32_eq : (box19941_26_gram114_run0.bind (run row19941Orientation.signs 25 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b6526052)) = box19941_26_gram114_run32 := by decide +kernel

private theorem box19941_26_gram114_run : box19941_26_gram113_left.bind (run row19941Orientation.signs 57 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b65260526532b6716351b251803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031) = box19941_26_gram114_run32 :=
  run_from_eq row19941Orientation.signs 32 25 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b65260526532b6716351b251803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031 box19941_26_gram114_run0_eq (box19941_26_gram114_run32_eq)

def box19941_26_gram114 : Tree 12 := .close 57 0x54b353626340321060b421536052653264b1635161b0b6808694615360526532635184b064b061b0b68032108694b65260526532b6716351b251803164b061b02130321081b321536052653243b1b671435184b081b061b06320531080b3b652605254b150b140b1b671b251b051b731b031
private theorem box19941_26_gram114_checked : box19941_26_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram113_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram114_run (by decide +kernel)

private def box19941_26_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram113_right.bind (run row19941Orientation.signs 12 0x65716120605270b150b1b073708181b3b652b251b051b731))).map Grid.toRows)
private def box19941_26_gram115_run0 : Option (Grid 12) := box19941_26_gram115_run0Rows.map Grid.ofRows
private theorem box19941_26_gram115_run0_eq : (box19941_26_gram113_right.bind (run row19941Orientation.signs 12 0x65716120605270b150b1b073708181b3b652b251b051b731)) = box19941_26_gram115_run0 := by decide +kernel

private theorem box19941_26_gram115_run : box19941_26_gram113_right.bind (run row19941Orientation.signs 12 0x65716120605270b150b1b073708181b3b652b251b051b731) = box19941_26_gram115_run0 :=
  box19941_26_gram115_run0_eq

private def box19941_26_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram115_run0 0 0 4 11 (61637225061036) false).map Grid.toRows)
private def box19941_26_gram115_left : Option (Grid 12) := box19941_26_gram115_leftRows.map Grid.ofRows
private theorem box19941_26_gram115_left_eq : splitChild? row19941Orientation.signs box19941_26_gram115_run0 0 0 4 11 (61637225061036) false = box19941_26_gram115_left := by decide +kernel

private def box19941_26_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram115_run0 0 0 4 11 (61637225061036) true).map Grid.toRows)
private def box19941_26_gram115_right : Option (Grid 12) := box19941_26_gram115_rightRows.map Grid.ofRows
private theorem box19941_26_gram115_right_eq : splitChild? row19941Orientation.signs box19941_26_gram115_run0 0 0 4 11 (61637225061036) true = box19941_26_gram115_right := by decide +kernel

private def box19941_26_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram115_left.bind (run row19941Orientation.signs 14 0x653264b1b67184b063206120605240b18173b073435171baa1b454b1))).map Grid.toRows)
private def box19941_26_gram116_run0 : Option (Grid 12) := box19941_26_gram116_run0Rows.map Grid.ofRows
private theorem box19941_26_gram116_run0_eq : (box19941_26_gram115_left.bind (run row19941Orientation.signs 14 0x653264b1b67184b063206120605240b18173b073435171baa1b454b1)) = box19941_26_gram116_run0 := by decide +kernel

private theorem box19941_26_gram116_run : box19941_26_gram115_left.bind (run row19941Orientation.signs 14 0x653264b1b67184b063206120605240b18173b073435171baa1b454b1) = box19941_26_gram116_run0 :=
  box19941_26_gram116_run0_eq

private def box19941_26_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram116_run0 0 0 3 11 (-123887935485336) false).map Grid.toRows)
private def box19941_26_gram116_left : Option (Grid 12) := box19941_26_gram116_leftRows.map Grid.ofRows
private theorem box19941_26_gram116_left_eq : splitChild? row19941Orientation.signs box19941_26_gram116_run0 0 0 3 11 (-123887935485336) false = box19941_26_gram116_left := by decide +kernel

private def box19941_26_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram116_run0 0 0 3 11 (-123887935485336) true).map Grid.toRows)
private def box19941_26_gram116_right : Option (Grid 12) := box19941_26_gram116_rightRows.map Grid.ofRows
private theorem box19941_26_gram116_right_eq : splitChild? row19941Orientation.signs box19941_26_gram116_run0 0 0 3 11 (-123887935485336) true = box19941_26_gram116_right := by decide +kernel

private def box19941_26_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram116_left.bind (run row19941Orientation.signs 21 0x612061b460b4b671612060b4b67165326320612060b48173605250b140b1b671703171ba87b3b073b731))).map Grid.toRows)
private def box19941_26_gram117_run0 : Option (Grid 12) := box19941_26_gram117_run0Rows.map Grid.ofRows
private theorem box19941_26_gram117_run0_eq : (box19941_26_gram116_left.bind (run row19941Orientation.signs 21 0x612061b460b4b671612060b4b67165326320612060b48173605250b140b1b671703171ba87b3b073b731)) = box19941_26_gram117_run0 := by decide +kernel

private theorem box19941_26_gram117_run : box19941_26_gram116_left.bind (run row19941Orientation.signs 21 0x612061b460b4b671612060b4b67165326320612060b48173605250b140b1b671703171ba87b3b073b731) = box19941_26_gram117_run0 :=
  box19941_26_gram117_run0_eq

private def box19941_26_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram117_run0 0 0 1 11 (67296380554154) false).map Grid.toRows)
private def box19941_26_gram117_left : Option (Grid 12) := box19941_26_gram117_leftRows.map Grid.ofRows
private theorem box19941_26_gram117_left_eq : splitChild? row19941Orientation.signs box19941_26_gram117_run0 0 0 1 11 (67296380554154) false = box19941_26_gram117_left := by decide +kernel

private def box19941_26_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram117_run0 0 0 1 11 (67296380554154) true).map Grid.toRows)
private def box19941_26_gram117_right : Option (Grid 12) := box19941_26_gram117_rightRows.map Grid.ofRows
private theorem box19941_26_gram117_right_eq : splitChild? row19941Orientation.signs box19941_26_gram117_run0 0 0 1 11 (67296380554154) true = box19941_26_gram117_right := by decide +kernel

private def box19941_26_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram117_left.bind (run row19941Orientation.signs 32 0x6530631061b460b4b0545062605264b153b1b6a1b67161b0b6a0a63065206320531071baa1b461b4a0b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_26_gram118_run0 : Option (Grid 12) := box19941_26_gram118_run0Rows.map Grid.ofRows
private theorem box19941_26_gram118_run0_eq : (box19941_26_gram117_left.bind (run row19941Orientation.signs 32 0x6530631061b460b4b0545062605264b153b1b6a1b67161b0b6a0a63065206320531071baa1b461b4a0b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031)) = box19941_26_gram118_run0 := by decide +kernel

private def box19941_26_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram118_run0.bind (run row19941Orientation.signs 3 0x6530631061b4))).map Grid.toRows)
private def box19941_26_gram118_run32 : Option (Grid 12) := box19941_26_gram118_run32Rows.map Grid.ofRows
private theorem box19941_26_gram118_run32_eq : (box19941_26_gram118_run0.bind (run row19941Orientation.signs 3 0x6530631061b4)) = box19941_26_gram118_run32 := by decide +kernel

private theorem box19941_26_gram118_run : box19941_26_gram117_left.bind (run row19941Orientation.signs 35 0x6530631061b460b4b0545062605264b153b1b6a1b67161b0b6a0a63065206320531071baa1b461b4a0b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031) = box19941_26_gram118_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x6530631061b460b4b0545062605264b153b1b6a1b67161b0b6a0a63065206320531071baa1b461b4a0b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031 box19941_26_gram118_run0_eq (box19941_26_gram118_run32_eq)

def box19941_26_gram118 : Tree 12 := .close 35 0x6530631061b460b4b0545062605264b153b1b6a1b67161b0b6a0a63065206320531071baa1b461b4a0b460b4b652605264b154b1a3b1a0b150b140b1b671b251b051b731b031
private theorem box19941_26_gram118_checked : box19941_26_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram118_run (by decide +kernel)

private def box19941_26_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram117_right.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b486949184b67184b064b06180b6a786948073605264b150b140b19781b671703184b0a630612071bab6a761b4a0b460b487b381b380b3b0736052a6b164b1a3b1a0b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_26_gram119_run0 : Option (Grid 12) := box19941_26_gram119_run0Rows.map Grid.ofRows
private theorem box19941_26_gram119_run0_eq : (box19941_26_gram117_right.bind (run row19941Orientation.signs 32 0x809490629271976172616180726061b460b486949184b67184b064b06180b6a786948073605264b150b140b19781b671703184b0a630612071bab6a761b4a0b460b487b381b380b3b0736052a6b164b1a3b1a0b150b140b1b671b731b031)) = box19941_26_gram119_run0 := by decide +kernel

private def box19941_26_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram119_run0.bind (run row19941Orientation.signs 15 0x809490629271976172616180726061b460b486949184b67184b064b06180))).map Grid.toRows)
private def box19941_26_gram119_run32 : Option (Grid 12) := box19941_26_gram119_run32Rows.map Grid.ofRows
private theorem box19941_26_gram119_run32_eq : (box19941_26_gram119_run0.bind (run row19941Orientation.signs 15 0x809490629271976172616180726061b460b486949184b67184b064b06180)) = box19941_26_gram119_run32 := by decide +kernel

private theorem box19941_26_gram119_run : box19941_26_gram117_right.bind (run row19941Orientation.signs 47 0x809490629271976172616180726061b460b486949184b67184b064b06180b6a786948073605264b150b140b19781b671703184b0a630612071bab6a761b4a0b460b487b381b380b3b0736052a6b164b1a3b1a0b150b140b1b671b731b031) = box19941_26_gram119_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x809490629271976172616180726061b460b486949184b67184b064b06180b6a786948073605264b150b140b19781b671703184b0a630612071bab6a761b4a0b460b487b381b380b3b0736052a6b164b1a3b1a0b150b140b1b671b731b031 box19941_26_gram119_run0_eq (box19941_26_gram119_run32_eq)

def box19941_26_gram119 : Tree 12 := .close 47 0x809490629271976172616180726061b460b486949184b67184b064b06180b6a786948073605264b150b140b19781b671703184b0a630612071bab6a761b4a0b460b487b381b380b3b0736052a6b164b1a3b1a0b150b140b1b671b731b031
private theorem box19941_26_gram119_checked : box19941_26_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram119_run (by decide +kernel)

def box19941_26_gram117 : Tree 12 := .split 21 0x612061b460b4b671612060b4b67165326320612060b48173605250b140b1b671703171ba87b3b073b731 1 11 (67296380554154) box19941_26_gram118 box19941_26_gram119
private theorem box19941_26_gram117_checked : box19941_26_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram116_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram117_run box19941_26_gram117_left_eq box19941_26_gram117_right_eq box19941_26_gram118_checked box19941_26_gram119_checked

private def box19941_26_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram116_right.bind (run row19941Orientation.signs 32 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680a6306320b6a7a3b461b460b486949384918490846052653243b1b671904184b064b061b0a63063204310a0b460b4918481b380b36052a3b1a0b150b140b1b031))).map Grid.toRows)
private def box19941_26_gram120_run0 : Option (Grid 12) := box19941_26_gram120_run0Rows.map Grid.ofRows
private theorem box19941_26_gram120_run0_eq : (box19941_26_gram116_right.bind (run row19941Orientation.signs 32 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680a6306320b6a7a3b461b460b486949384918490846052653243b1b671904184b064b061b0a63063204310a0b460b4918481b380b36052a3b1a0b150b140b1b031)) = box19941_26_gram120_run0 := by decide +kernel

private def box19941_26_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram120_run0.bind (run row19941Orientation.signs 13 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680))).map Grid.toRows)
private def box19941_26_gram120_run32 : Option (Grid 12) := box19941_26_gram120_run32Rows.map Grid.ofRows
private theorem box19941_26_gram120_run32_eq : (box19941_26_gram120_run0.bind (run row19941Orientation.signs 13 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680)) = box19941_26_gram120_run32 := by decide +kernel

private theorem box19941_26_gram120_run : box19941_26_gram116_right.bind (run row19941Orientation.signs 45 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680a6306320b6a7a3b461b460b486949384918490846052653243b1b671904184b064b061b0a63063204310a0b460b4918481b380b36052a3b1a0b150b140b1b031) = box19941_26_gram120_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680a6306320b6a7a3b461b460b486949384918490846052653243b1b671904184b064b061b0a63063204310a0b460b4918481b380b36052a3b1a0b150b140b1b031 box19941_26_gram120_run0_eq (box19941_26_gram120_run32_eq)

def box19941_26_gram120 : Tree 12 := .close 45 0x6094906490626052653264b160b1b6a16351923161b0b6a0b680a6306320b6a7a3b461b460b486949384918490846052653243b1b671904184b064b061b0a63063204310a0b460b4918481b380b36052a3b1a0b150b140b1b031
private theorem box19941_26_gram120_checked : box19941_26_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram120_run (by decide +kernel)

def box19941_26_gram116 : Tree 12 := .split 14 0x653264b1b67184b063206120605240b18173b073435171baa1b454b1 3 11 (-123887935485336) box19941_26_gram117 box19941_26_gram120
private theorem box19941_26_gram116_checked : box19941_26_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_26_gram116_run box19941_26_gram116_left_eq box19941_26_gram116_right_eq box19941_26_gram117_checked box19941_26_gram120_checked

private def box19941_26_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram115_right.bind (run row19941Orientation.signs 8 0xb671615265326370703171baa1b454b1))).map Grid.toRows)
private def box19941_26_gram121_run0 : Option (Grid 12) := box19941_26_gram121_run0Rows.map Grid.ofRows
private theorem box19941_26_gram121_run0_eq : (box19941_26_gram115_right.bind (run row19941Orientation.signs 8 0xb671615265326370703171baa1b454b1)) = box19941_26_gram121_run0 := by decide +kernel

private theorem box19941_26_gram121_run : box19941_26_gram115_right.bind (run row19941Orientation.signs 8 0xb671615265326370703171baa1b454b1) = box19941_26_gram121_run0 :=
  box19941_26_gram121_run0_eq

private def box19941_26_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram121_run0 0 0 3 11 (-123887935485336) false).map Grid.toRows)
private def box19941_26_gram121_left : Option (Grid 12) := box19941_26_gram121_leftRows.map Grid.ofRows
private theorem box19941_26_gram121_left_eq : splitChild? row19941Orientation.signs box19941_26_gram121_run0 0 0 3 11 (-123887935485336) false = box19941_26_gram121_left := by decide +kernel

private def box19941_26_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_26_gram121_run0 0 0 3 11 (-123887935485336) true).map Grid.toRows)
private def box19941_26_gram121_right : Option (Grid 12) := box19941_26_gram121_rightRows.map Grid.ofRows
private theorem box19941_26_gram121_right_eq : splitChild? row19941Orientation.signs box19941_26_gram121_run0 0 0 3 11 (-123887935485336) true = box19941_26_gram121_right := by decide +kernel

private def box19941_26_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram121_left.bind (run row19941Orientation.signs 15 0xba71b7a1b74174ba71bab74174bab74174bab74174bab74174ba74b1b731))).map Grid.toRows)
private def box19941_26_gram122_run0 : Option (Grid 12) := box19941_26_gram122_run0Rows.map Grid.ofRows
private theorem box19941_26_gram122_run0_eq : (box19941_26_gram121_left.bind (run row19941Orientation.signs 15 0xba71b7a1b74174ba71bab74174bab74174bab74174bab74174ba74b1b731)) = box19941_26_gram122_run0 := by decide +kernel

private theorem box19941_26_gram122_run : box19941_26_gram121_left.bind (run row19941Orientation.signs 15 0xba71b7a1b74174ba71bab74174bab74174bab74174bab74174ba74b1b731) = box19941_26_gram122_run0 :=
  box19941_26_gram122_run0_eq

def box19941_26_gram122 : Tree 12 := .close 15 0xba71b7a1b74174ba71bab74174bab74174bab74174bab74174ba74b1b731
private theorem box19941_26_gram122_checked : box19941_26_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_26_gram122_run (by decide +kernel)

private def box19941_26_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram121_right.bind (run row19941Orientation.signs 32 0xb064b6546052653264b1b6a1637161b0b6806370321061b460b48694215360526532b6a1b67184b064b061b06370a6305310a0b460b480b36052a3b1a0b150b140b1b031))).map Grid.toRows)
private def box19941_26_gram123_run0 : Option (Grid 12) := box19941_26_gram123_run0Rows.map Grid.ofRows
private theorem box19941_26_gram123_run0_eq : (box19941_26_gram121_right.bind (run row19941Orientation.signs 32 0xb064b6546052653264b1b6a1637161b0b6806370321061b460b48694215360526532b6a1b67184b064b061b06370a6305310a0b460b480b36052a3b1a0b150b140b1b031)) = box19941_26_gram123_run0 := by decide +kernel

private def box19941_26_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_26_gram123_run0.bind (run row19941Orientation.signs 2 0xb064b654))).map Grid.toRows)
private def box19941_26_gram123_run32 : Option (Grid 12) := box19941_26_gram123_run32Rows.map Grid.ofRows
private theorem box19941_26_gram123_run32_eq : (box19941_26_gram123_run0.bind (run row19941Orientation.signs 2 0xb064b654)) = box19941_26_gram123_run32 := by decide +kernel

private theorem box19941_26_gram123_run : box19941_26_gram121_right.bind (run row19941Orientation.signs 34 0xb064b6546052653264b1b6a1637161b0b6806370321061b460b48694215360526532b6a1b67184b064b061b06370a6305310a0b460b480b36052a3b1a0b150b140b1b031) = box19941_26_gram123_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0xb064b6546052653264b1b6a1637161b0b6806370321061b460b48694215360526532b6a1b67184b064b061b06370a6305310a0b460b480b36052a3b1a0b150b140b1b031 box19941_26_gram123_run0_eq (box19941_26_gram123_run32_eq)

def box19941_26_gram123 : Tree 12 := .close 34 0xb064b6546052653264b1b6a1637161b0b6806370321061b460b48694215360526532b6a1b67184b064b061b06370a6305310a0b460b480b36052a3b1a0b150b140b1b031
private theorem box19941_26_gram123_checked : box19941_26_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_26_gram123_run (by decide +kernel)

def box19941_26_gram121 : Tree 12 := .split 8 0xb671615265326370703171baa1b454b1 3 11 (-123887935485336) box19941_26_gram122 box19941_26_gram123
private theorem box19941_26_gram121_checked : box19941_26_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram121_run box19941_26_gram121_left_eq box19941_26_gram121_right_eq box19941_26_gram122_checked box19941_26_gram123_checked

def box19941_26_gram115 : Tree 12 := .split 12 0x65716120605270b150b1b073708181b3b652b251b051b731 4 11 (61637225061036) box19941_26_gram116 box19941_26_gram121
private theorem box19941_26_gram115_checked : box19941_26_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram115_run box19941_26_gram115_left_eq box19941_26_gram115_right_eq box19941_26_gram116_checked box19941_26_gram121_checked

def box19941_26_gram113 : Tree 12 := .split 4 0xb073708187b381b3 1 11 (61637225061036) box19941_26_gram114 box19941_26_gram115
private theorem box19941_26_gram113_checked : box19941_26_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram99_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram113_run box19941_26_gram113_left_eq box19941_26_gram113_right_eq box19941_26_gram114_checked box19941_26_gram115_checked

def box19941_26_gram99 : Tree 12 := .split 2 0xa051a1b4 3 11 (-129547090978454) box19941_26_gram100 box19941_26_gram113
theorem box19941_26_gram99_checked : box19941_26_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_26_gram69_right = true :=
  Tree.checkToFrom_split_eq box19941_26_gram99_run box19941_26_gram99_left_eq box19941_26_gram99_right_eq box19941_26_gram100_checked box19941_26_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
