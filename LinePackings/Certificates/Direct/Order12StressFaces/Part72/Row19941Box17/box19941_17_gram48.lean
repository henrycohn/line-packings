module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_17_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram47_left.bind (run row19941Orientation.signs 4 0x4371b05274b1b251))).map Grid.toRows)
private def box19941_17_gram48_run0 : Option (Grid 12) := box19941_17_gram48_run0Rows.map Grid.ofRows
private theorem box19941_17_gram48_run0_eq : (box19941_17_gram47_left.bind (run row19941Orientation.signs 4 0x4371b05274b1b251)) = box19941_17_gram48_run0 := by decide +kernel

private theorem box19941_17_gram48_run : box19941_17_gram47_left.bind (run row19941Orientation.signs 4 0x4371b05274b1b251) = box19941_17_gram48_run0 :=
  box19941_17_gram48_run0_eq

private def box19941_17_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram48_run0 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram48_left : Option (Grid 12) := box19941_17_gram48_leftRows.map Grid.ofRows
private theorem box19941_17_gram48_left_eq : splitChild? row19941Orientation.signs box19941_17_gram48_run0 0 0 4 11 (45816331701842) false = box19941_17_gram48_left := by decide +kernel

private def box19941_17_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram48_run0 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram48_right : Option (Grid 12) := box19941_17_gram48_rightRows.map Grid.ofRows
private theorem box19941_17_gram48_right_eq : splitChild? row19941Orientation.signs box19941_17_gram48_run0 0 0 4 11 (45816331701842) true = box19941_17_gram48_right := by decide +kernel

private theorem box19941_17_gram49_run : box19941_17_gram48_left.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram48_left :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram48_left

private def box19941_17_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram48_left 0 0 3 11 (-126464569001376) false).map Grid.toRows)
private def box19941_17_gram49_left : Option (Grid 12) := box19941_17_gram49_leftRows.map Grid.ofRows
private theorem box19941_17_gram49_left_eq : splitChild? row19941Orientation.signs box19941_17_gram48_left 0 0 3 11 (-126464569001376) false = box19941_17_gram49_left := by decide +kernel

private def box19941_17_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram48_left 0 0 3 11 (-126464569001376) true).map Grid.toRows)
private def box19941_17_gram49_right : Option (Grid 12) := box19941_17_gram49_rightRows.map Grid.ofRows
private theorem box19941_17_gram49_right_eq : splitChild? row19941Orientation.signs box19941_17_gram48_left 0 0 3 11 (-126464569001376) true = box19941_17_gram49_right := by decide +kernel

private def box19941_17_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram49_left.bind (run row19941Orientation.signs 3 0x81b093b8b031))).map Grid.toRows)
private def box19941_17_gram50_run0 : Option (Grid 12) := box19941_17_gram50_run0Rows.map Grid.ofRows
private theorem box19941_17_gram50_run0_eq : (box19941_17_gram49_left.bind (run row19941Orientation.signs 3 0x81b093b8b031)) = box19941_17_gram50_run0 := by decide +kernel

private theorem box19941_17_gram50_run : box19941_17_gram49_left.bind (run row19941Orientation.signs 3 0x81b093b8b031) = box19941_17_gram50_run0 :=
  box19941_17_gram50_run0_eq

private def box19941_17_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram50_run0 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram50_left : Option (Grid 12) := box19941_17_gram50_leftRows.map Grid.ofRows
private theorem box19941_17_gram50_left_eq : splitChild? row19941Orientation.signs box19941_17_gram50_run0 0 0 1 11 (34295154944766) false = box19941_17_gram50_left := by decide +kernel

private def box19941_17_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram50_run0 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram50_right : Option (Grid 12) := box19941_17_gram50_rightRows.map Grid.ofRows
private theorem box19941_17_gram50_right_eq : splitChild? row19941Orientation.signs box19941_17_gram50_run0 0 0 1 11 (34295154944766) true = box19941_17_gram50_right := by decide +kernel

private def box19941_17_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram50_left.bind (run row19941Orientation.signs 32 0x813080944093906293b8609490849083b9439243906284b064b093b8b9439243b6526052803193b850b484b381b34253b94354b143b142b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_17_gram51_run0 : Option (Grid 12) := box19941_17_gram51_run0Rows.map Grid.ofRows
private theorem box19941_17_gram51_run0_eq : (box19941_17_gram50_left.bind (run row19941Orientation.signs 32 0x813080944093906293b8609490849083b9439243906284b064b093b8b9439243b6526052803193b850b484b381b34253b94354b143b142b140b1b671b251b731b031)) = box19941_17_gram51_run0 := by decide +kernel

private def box19941_17_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram51_run0.bind (run row19941Orientation.signs 1 0x8130))).map Grid.toRows)
private def box19941_17_gram51_run32 : Option (Grid 12) := box19941_17_gram51_run32Rows.map Grid.ofRows
private theorem box19941_17_gram51_run32_eq : (box19941_17_gram51_run0.bind (run row19941Orientation.signs 1 0x8130)) = box19941_17_gram51_run32 := by decide +kernel

private theorem box19941_17_gram51_run : box19941_17_gram50_left.bind (run row19941Orientation.signs 33 0x813080944093906293b8609490849083b9439243906284b064b093b8b9439243b6526052803193b850b484b381b34253b94354b143b142b140b1b671b251b731b031) = box19941_17_gram51_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0x813080944093906293b8609490849083b9439243906284b064b093b8b9439243b6526052803193b850b484b381b34253b94354b143b142b140b1b671b251b731b031 box19941_17_gram51_run0_eq (box19941_17_gram51_run32_eq)

def box19941_17_gram51 : Tree 12 := .close 33 0x813080944093906293b8609490849083b9439243906284b064b093b8b9439243b6526052803193b850b484b381b34253b94354b143b142b140b1b671b251b731b031
private theorem box19941_17_gram51_checked : box19941_17_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram50_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram51_run (by decide +kernel)

private def box19941_17_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram50_right.bind (run row19941Orientation.signs 24 0xb680b640869460526532b671635184b064b061b0b6526052653250b1b6718031652050b481b354b140b1b051b731b031))).map Grid.toRows)
private def box19941_17_gram52_run0 : Option (Grid 12) := box19941_17_gram52_run0Rows.map Grid.ofRows
private theorem box19941_17_gram52_run0_eq : (box19941_17_gram50_right.bind (run row19941Orientation.signs 24 0xb680b640869460526532b671635184b064b061b0b6526052653250b1b6718031652050b481b354b140b1b051b731b031)) = box19941_17_gram52_run0 := by decide +kernel

private theorem box19941_17_gram52_run : box19941_17_gram50_right.bind (run row19941Orientation.signs 24 0xb680b640869460526532b671635184b064b061b0b6526052653250b1b6718031652050b481b354b140b1b051b731b031) = box19941_17_gram52_run0 :=
  box19941_17_gram52_run0_eq

def box19941_17_gram52 : Tree 12 := .close 24 0xb680b640869460526532b671635184b064b061b0b6526052653250b1b6718031652050b481b354b140b1b051b731b031
private theorem box19941_17_gram52_checked : box19941_17_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram50_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram52_run (by decide +kernel)

def box19941_17_gram50 : Tree 12 := .split 3 0x81b093b8b031 1 11 (34295154944766) box19941_17_gram51 box19941_17_gram52
private theorem box19941_17_gram50_checked : box19941_17_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram49_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram50_run box19941_17_gram50_left_eq box19941_17_gram50_right_eq box19941_17_gram51_checked box19941_17_gram52_checked

private def box19941_17_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram49_right.bind (run row19941Orientation.signs 2 0x543143b1))).map Grid.toRows)
private def box19941_17_gram53_run0 : Option (Grid 12) := box19941_17_gram53_run0Rows.map Grid.ofRows
private theorem box19941_17_gram53_run0_eq : (box19941_17_gram49_right.bind (run row19941Orientation.signs 2 0x543143b1)) = box19941_17_gram53_run0 := by decide +kernel

private theorem box19941_17_gram53_run : box19941_17_gram49_right.bind (run row19941Orientation.signs 2 0x543143b1) = box19941_17_gram53_run0 :=
  box19941_17_gram53_run0_eq

private def box19941_17_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram53_run0 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram53_left : Option (Grid 12) := box19941_17_gram53_leftRows.map Grid.ofRows
private theorem box19941_17_gram53_left_eq : splitChild? row19941Orientation.signs box19941_17_gram53_run0 0 0 1 11 (34295154944766) false = box19941_17_gram53_left := by decide +kernel

private def box19941_17_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram53_run0 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram53_right : Option (Grid 12) := box19941_17_gram53_rightRows.map Grid.ofRows
private theorem box19941_17_gram53_right_eq : splitChild? row19941Orientation.signs box19941_17_gram53_run0 0 0 1 11 (34295154944766) true = box19941_17_gram53_right := by decide +kernel

private def box19941_17_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram53_left.bind (run row19941Orientation.signs 32 0x20966094904390626052603240b1502164b021b0321093b89083b2532153b9439243b05260526532603242b140b1b671502161b021b06320321093b8b2532153b943b652b0526052b671534121b0b210938484b354b143b150b1b731b031))).map Grid.toRows)
private def box19941_17_gram54_run0 : Option (Grid 12) := box19941_17_gram54_run0Rows.map Grid.ofRows
private theorem box19941_17_gram54_run0_eq : (box19941_17_gram53_left.bind (run row19941Orientation.signs 32 0x20966094904390626052603240b1502164b021b0321093b89083b2532153b9439243b05260526532603242b140b1b671502161b021b06320321093b8b2532153b943b652b0526052b671534121b0b210938484b354b143b150b1b731b031)) = box19941_17_gram54_run0 := by decide +kernel

private def box19941_17_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram54_run0.bind (run row19941Orientation.signs 15 0x20966094904390626052603240b1502164b021b0321093b89083b2532153))).map Grid.toRows)
private def box19941_17_gram54_run32 : Option (Grid 12) := box19941_17_gram54_run32Rows.map Grid.ofRows
private theorem box19941_17_gram54_run32_eq : (box19941_17_gram54_run0.bind (run row19941Orientation.signs 15 0x20966094904390626052603240b1502164b021b0321093b89083b2532153)) = box19941_17_gram54_run32 := by decide +kernel

private theorem box19941_17_gram54_run : box19941_17_gram53_left.bind (run row19941Orientation.signs 47 0x20966094904390626052603240b1502164b021b0321093b89083b2532153b9439243b05260526532603242b140b1b671502161b021b06320321093b8b2532153b943b652b0526052b671534121b0b210938484b354b143b150b1b731b031) = box19941_17_gram54_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x20966094904390626052603240b1502164b021b0321093b89083b2532153b9439243b05260526532603242b140b1b671502161b021b06320321093b8b2532153b943b652b0526052b671534121b0b210938484b354b143b150b1b731b031 box19941_17_gram54_run0_eq (box19941_17_gram54_run32_eq)

def box19941_17_gram54 : Tree 12 := .close 47 0x20966094904390626052603240b1502164b021b0321093b89083b2532153b9439243b05260526532603242b140b1b671502161b021b06320321093b8b2532153b943b652b0526052b671534121b0b210938484b354b143b150b1b731b031
private theorem box19941_17_gram54_checked : box19941_17_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram54_run (by decide +kernel)

private def box19941_17_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram53_right.bind (run row19941Orientation.signs 29 0x86b0b680b640869484b380b3b453b043b6526052653253b150b163514351534164b061b0b340b21043b550b4b65254b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_17_gram55_run0 : Option (Grid 12) := box19941_17_gram55_run0Rows.map Grid.ofRows
private theorem box19941_17_gram55_run0_eq : (box19941_17_gram53_right.bind (run row19941Orientation.signs 29 0x86b0b680b640869484b380b3b453b043b6526052653253b150b163514351534164b061b0b340b21043b550b4b65254b140b1b671b051b731b031)) = box19941_17_gram55_run0 := by decide +kernel

private theorem box19941_17_gram55_run : box19941_17_gram53_right.bind (run row19941Orientation.signs 29 0x86b0b680b640869484b380b3b453b043b6526052653253b150b163514351534164b061b0b340b21043b550b4b65254b140b1b671b051b731b031) = box19941_17_gram55_run0 :=
  box19941_17_gram55_run0_eq

def box19941_17_gram55 : Tree 12 := .close 29 0x86b0b680b640869484b380b3b453b043b6526052653253b150b163514351534164b061b0b340b21043b550b4b65254b140b1b671b051b731b031
private theorem box19941_17_gram55_checked : box19941_17_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram55_run (by decide +kernel)

def box19941_17_gram53 : Tree 12 := .split 2 0x543143b1 1 11 (34295154944766) box19941_17_gram54 box19941_17_gram55
private theorem box19941_17_gram53_checked : box19941_17_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram53_run box19941_17_gram53_left_eq box19941_17_gram53_right_eq box19941_17_gram54_checked box19941_17_gram55_checked

def box19941_17_gram49 : Tree 12 := .split 0 0x0 3 11 (-126464569001376) box19941_17_gram50 box19941_17_gram53
private theorem box19941_17_gram49_checked : box19941_17_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram48_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram49_run box19941_17_gram49_left_eq box19941_17_gram49_right_eq box19941_17_gram50_checked box19941_17_gram53_checked

private def box19941_17_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram48_right.bind (run row19941Orientation.signs 2 0x437174b1))).map Grid.toRows)
private def box19941_17_gram56_run0 : Option (Grid 12) := box19941_17_gram56_run0Rows.map Grid.ofRows
private theorem box19941_17_gram56_run0_eq : (box19941_17_gram48_right.bind (run row19941Orientation.signs 2 0x437174b1)) = box19941_17_gram56_run0 := by decide +kernel

private theorem box19941_17_gram56_run : box19941_17_gram48_right.bind (run row19941Orientation.signs 2 0x437174b1) = box19941_17_gram56_run0 :=
  box19941_17_gram56_run0_eq

private def box19941_17_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram56_run0 0 0 3 11 (-126464569001376) false).map Grid.toRows)
private def box19941_17_gram56_left : Option (Grid 12) := box19941_17_gram56_leftRows.map Grid.ofRows
private theorem box19941_17_gram56_left_eq : splitChild? row19941Orientation.signs box19941_17_gram56_run0 0 0 3 11 (-126464569001376) false = box19941_17_gram56_left := by decide +kernel

private def box19941_17_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram56_run0 0 0 3 11 (-126464569001376) true).map Grid.toRows)
private def box19941_17_gram56_right : Option (Grid 12) := box19941_17_gram56_rightRows.map Grid.ofRows
private theorem box19941_17_gram56_right_eq : splitChild? row19941Orientation.signs box19941_17_gram56_run0 0 0 3 11 (-126464569001376) true = box19941_17_gram56_right := by decide +kernel

private def box19941_17_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram56_left.bind (run row19941Orientation.signs 5 0x43b081b093b840b1b031))).map Grid.toRows)
private def box19941_17_gram57_run0 : Option (Grid 12) := box19941_17_gram57_run0Rows.map Grid.ofRows
private theorem box19941_17_gram57_run0_eq : (box19941_17_gram56_left.bind (run row19941Orientation.signs 5 0x43b081b093b840b1b031)) = box19941_17_gram57_run0 := by decide +kernel

private theorem box19941_17_gram57_run : box19941_17_gram56_left.bind (run row19941Orientation.signs 5 0x43b081b093b840b1b031) = box19941_17_gram57_run0 :=
  box19941_17_gram57_run0_eq

private def box19941_17_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram57_run0 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram57_left : Option (Grid 12) := box19941_17_gram57_leftRows.map Grid.ofRows
private theorem box19941_17_gram57_left_eq : splitChild? row19941Orientation.signs box19941_17_gram57_run0 0 0 1 11 (34295154944766) false = box19941_17_gram57_left := by decide +kernel

private def box19941_17_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram57_run0 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram57_right : Option (Grid 12) := box19941_17_gram57_rightRows.map Grid.ofRows
private theorem box19941_17_gram57_right_eq : splitChild? row19941Orientation.signs box19941_17_gram57_run0 0 0 1 11 (34295154944766) true = box19941_17_gram57_right := by decide +kernel

private def box19941_17_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram57_left.bind (run row19941Orientation.signs 8 0x85b1657161b081b3b652b671b731b031))).map Grid.toRows)
private def box19941_17_gram58_run0 : Option (Grid 12) := box19941_17_gram58_run0Rows.map Grid.ofRows
private theorem box19941_17_gram58_run0_eq : (box19941_17_gram57_left.bind (run row19941Orientation.signs 8 0x85b1657161b081b3b652b671b731b031)) = box19941_17_gram58_run0 := by decide +kernel

private theorem box19941_17_gram58_run : box19941_17_gram57_left.bind (run row19941Orientation.signs 8 0x85b1657161b081b3b652b671b731b031) = box19941_17_gram58_run0 :=
  box19941_17_gram58_run0_eq

private def box19941_17_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram58_run0 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram58_left : Option (Grid 12) := box19941_17_gram58_leftRows.map Grid.ofRows
private theorem box19941_17_gram58_left_eq : splitChild? row19941Orientation.signs box19941_17_gram58_run0 0 0 4 11 (57337508458918) false = box19941_17_gram58_left := by decide +kernel

private def box19941_17_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram58_run0 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram58_right : Option (Grid 12) := box19941_17_gram58_rightRows.map Grid.ofRows
private theorem box19941_17_gram58_right_eq : splitChild? row19941Orientation.signs box19941_17_gram58_run0 0 0 4 11 (57337508458918) true = box19941_17_gram58_right := by decide +kernel

private def box19941_17_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram58_left.bind (run row19941Orientation.signs 32 0x90769785976597539543904395327532653293b8729692769785637587b39083b943954392436532603263b172b170b1b7a161b0213075ba93b871b3b9439562b6526052b7a1b240324093b8a5b4a1b450b44253b94354b143b142b140b1))).map Grid.toRows)
private def box19941_17_gram59_run0 : Option (Grid 12) := box19941_17_gram59_run0Rows.map Grid.ofRows
private theorem box19941_17_gram59_run0_eq : (box19941_17_gram58_left.bind (run row19941Orientation.signs 32 0x90769785976597539543904395327532653293b8729692769785637587b39083b943954392436532603263b172b170b1b7a161b0213075ba93b871b3b9439562b6526052b7a1b240324093b8a5b4a1b450b44253b94354b143b142b140b1)) = box19941_17_gram59_run0 := by decide +kernel

private def box19941_17_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram59_run0.bind (run row19941Orientation.signs 15 0x90769785976597539543904395327532653293b8729692769785637587b3))).map Grid.toRows)
private def box19941_17_gram59_run32 : Option (Grid 12) := box19941_17_gram59_run32Rows.map Grid.ofRows
private theorem box19941_17_gram59_run32_eq : (box19941_17_gram59_run0.bind (run row19941Orientation.signs 15 0x90769785976597539543904395327532653293b8729692769785637587b3)) = box19941_17_gram59_run32 := by decide +kernel

private theorem box19941_17_gram59_run : box19941_17_gram58_left.bind (run row19941Orientation.signs 47 0x90769785976597539543904395327532653293b8729692769785637587b39083b943954392436532603263b172b170b1b7a161b0213075ba93b871b3b9439562b6526052b7a1b240324093b8a5b4a1b450b44253b94354b143b142b140b1) = box19941_17_gram59_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x90769785976597539543904395327532653293b8729692769785637587b39083b943954392436532603263b172b170b1b7a161b0213075ba93b871b3b9439562b6526052b7a1b240324093b8a5b4a1b450b44253b94354b143b142b140b1 box19941_17_gram59_run0_eq (box19941_17_gram59_run32_eq)

def box19941_17_gram59 : Tree 12 := .close 47 0x90769785976597539543904395327532653293b8729692769785637587b39083b943954392436532603263b172b170b1b7a161b0213075ba93b871b3b9439562b6526052b7a1b240324093b8a5b4a1b450b44253b94354b143b142b140b1
private theorem box19941_17_gram59_checked : box19941_17_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram59_run (by decide +kernel)

private def box19941_17_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram58_right.bind (run row19941Orientation.signs 32 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67475b371b3b0734253605265326032a5b174b142b170b1b7a1b6718541324074ba71baa1b450b484b3425354b143b140b164b0))).map Grid.toRows)
private def box19941_17_gram60_run0 : Option (Grid 12) := box19941_17_gram60_run0Rows.map Grid.ofRows
private theorem box19941_17_gram60_run0_eq : (box19941_17_gram58_right.bind (run row19941Orientation.signs 32 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67475b371b3b0734253605265326032a5b174b142b170b1b7a1b6718541324074ba71baa1b450b484b3425354b143b140b164b0)) = box19941_17_gram60_run0 := by decide +kernel

private def box19941_17_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram60_run0.bind (run row19941Orientation.signs 32 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b03240))).map Grid.toRows)
private def box19941_17_gram60_run32 : Option (Grid 12) := box19941_17_gram60_run32Rows.map Grid.ofRows
private theorem box19941_17_gram60_run32_eq : (box19941_17_gram60_run0.bind (run row19941Orientation.signs 32 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b03240)) = box19941_17_gram60_run32 := by decide +kernel

private def box19941_17_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram60_run32.bind (run row19941Orientation.signs 1 0x6340))).map Grid.toRows)
private def box19941_17_gram60_run64 : Option (Grid 12) := box19941_17_gram60_run64Rows.map Grid.ofRows
private theorem box19941_17_gram60_run64_eq : (box19941_17_gram60_run32.bind (run row19941Orientation.signs 1 0x6340)) = box19941_17_gram60_run64 := by decide +kernel

private theorem box19941_17_gram60_run : box19941_17_gram58_right.bind (run row19941Orientation.signs 65 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67475b371b3b0734253605265326032a5b174b142b170b1b7a1b6718541324074ba71baa1b450b484b3425354b143b140b164b0) = box19941_17_gram60_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67475b371b3b0734253605265326032a5b174b142b170b1b7a1b6718541324074ba71baa1b450b484b3425354b143b140b164b0 box19941_17_gram60_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b03240 box19941_17_gram60_run32_eq (box19941_17_gram60_run64_eq))

def box19941_17_gram60 : Tree 12 := .close 65 0x634064306498849686756375869460436052653284b03240643075ba64988675637550b4869487b3b0736052653263b142b160b140b1b7a1b67184b064b061b032402130b21075ba617575b450b4b67475b371b3b0734253605265326032a5b174b142b170b1b7a1b6718541324074ba71baa1b450b484b3425354b143b140b164b0
private theorem box19941_17_gram60_checked : box19941_17_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram60_run (by decide +kernel)

def box19941_17_gram58 : Tree 12 := .split 8 0x85b1657161b081b3b652b671b731b031 4 11 (57337508458918) box19941_17_gram59 box19941_17_gram60
private theorem box19941_17_gram58_checked : box19941_17_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram58_run box19941_17_gram58_left_eq box19941_17_gram58_right_eq box19941_17_gram59_checked box19941_17_gram60_checked

private def box19941_17_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram57_right.bind (run row19941Orientation.signs 32 0x409890b68496b9868694904186b064b0b6409184906260526532b671635184b064b061b09243b6526052653250b1b671657143515341803171baa1b450b481b3425354b143b140b1b251b051b731b031))).map Grid.toRows)
private def box19941_17_gram61_run0 : Option (Grid 12) := box19941_17_gram61_run0Rows.map Grid.ofRows
private theorem box19941_17_gram61_run0_eq : (box19941_17_gram57_right.bind (run row19941Orientation.signs 32 0x409890b68496b9868694904186b064b0b6409184906260526532b671635184b064b061b09243b6526052653250b1b671657143515341803171baa1b450b481b3425354b143b140b1b251b051b731b031)) = box19941_17_gram61_run0 := by decide +kernel

private def box19941_17_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram61_run0.bind (run row19941Orientation.signs 8 0x409890b68496b9868694904186b064b0))).map Grid.toRows)
private def box19941_17_gram61_run32 : Option (Grid 12) := box19941_17_gram61_run32Rows.map Grid.ofRows
private theorem box19941_17_gram61_run32_eq : (box19941_17_gram61_run0.bind (run row19941Orientation.signs 8 0x409890b68496b9868694904186b064b0)) = box19941_17_gram61_run32 := by decide +kernel

private theorem box19941_17_gram61_run : box19941_17_gram57_right.bind (run row19941Orientation.signs 40 0x409890b68496b9868694904186b064b0b6409184906260526532b671635184b064b061b09243b6526052653250b1b671657143515341803171baa1b450b481b3425354b143b140b1b251b051b731b031) = box19941_17_gram61_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x409890b68496b9868694904186b064b0b6409184906260526532b671635184b064b061b09243b6526052653250b1b671657143515341803171baa1b450b481b3425354b143b140b1b251b051b731b031 box19941_17_gram61_run0_eq (box19941_17_gram61_run32_eq)

def box19941_17_gram61 : Tree 12 := .close 40 0x409890b68496b9868694904186b064b0b6409184906260526532b671635184b064b061b09243b6526052653250b1b671657143515341803171baa1b450b481b3425354b143b140b1b251b051b731b031
private theorem box19941_17_gram61_checked : box19941_17_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram61_run (by decide +kernel)

def box19941_17_gram57 : Tree 12 := .split 5 0x43b081b093b840b1b031 1 11 (34295154944766) box19941_17_gram58 box19941_17_gram61
private theorem box19941_17_gram57_checked : box19941_17_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram56_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram57_run box19941_17_gram57_left_eq box19941_17_gram57_right_eq box19941_17_gram58_checked box19941_17_gram61_checked

private def box19941_17_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram56_right.bind (run row19941Orientation.signs 4 0x8143543184b343b1))).map Grid.toRows)
private def box19941_17_gram62_run0 : Option (Grid 12) := box19941_17_gram62_run0Rows.map Grid.ofRows
private theorem box19941_17_gram62_run0_eq : (box19941_17_gram56_right.bind (run row19941Orientation.signs 4 0x8143543184b343b1)) = box19941_17_gram62_run0 := by decide +kernel

private theorem box19941_17_gram62_run : box19941_17_gram56_right.bind (run row19941Orientation.signs 4 0x8143543184b343b1) = box19941_17_gram62_run0 :=
  box19941_17_gram62_run0_eq

private def box19941_17_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram62_run0 0 0 1 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram62_left : Option (Grid 12) := box19941_17_gram62_leftRows.map Grid.ofRows
private theorem box19941_17_gram62_left_eq : splitChild? row19941Orientation.signs box19941_17_gram62_run0 0 0 1 11 (34295154944766) false = box19941_17_gram62_left := by decide +kernel

private def box19941_17_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram62_run0 0 0 1 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram62_right : Option (Grid 12) := box19941_17_gram62_rightRows.map Grid.ofRows
private theorem box19941_17_gram62_right_eq : splitChild? row19941Orientation.signs box19941_17_gram62_run0 0 0 1 11 (34295154944766) true = box19941_17_gram62_right := by decide +kernel

private def box19941_17_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram62_left.bind (run row19941Orientation.signs 15 0xb05221b0b2533210215321b063203210b052803121b0b21081b3b731b031))).map Grid.toRows)
private def box19941_17_gram63_run0 : Option (Grid 12) := box19941_17_gram63_run0Rows.map Grid.ofRows
private theorem box19941_17_gram63_run0_eq : (box19941_17_gram62_left.bind (run row19941Orientation.signs 15 0xb05221b0b2533210215321b063203210b052803121b0b21081b3b731b031)) = box19941_17_gram63_run0 := by decide +kernel

private theorem box19941_17_gram63_run : box19941_17_gram62_left.bind (run row19941Orientation.signs 15 0xb05221b0b2533210215321b063203210b052803121b0b21081b3b731b031) = box19941_17_gram63_run0 :=
  box19941_17_gram63_run0_eq

private def box19941_17_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram63_run0 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram63_left : Option (Grid 12) := box19941_17_gram63_leftRows.map Grid.ofRows
private theorem box19941_17_gram63_left_eq : splitChild? row19941Orientation.signs box19941_17_gram63_run0 0 0 4 11 (57337508458918) false = box19941_17_gram63_left := by decide +kernel

private def box19941_17_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram63_run0 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram63_right : Option (Grid 12) := box19941_17_gram63_rightRows.map Grid.ofRows
private theorem box19941_17_gram63_right_eq : splitChild? row19941Orientation.signs box19941_17_gram63_run0 0 0 4 11 (57337508458918) true = box19941_17_gram63_right := by decide +kernel

private def box19941_17_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram63_left.bind (run row19941Orientation.signs 32 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b064306320321093b8b2532153b94395439243b052605265326032854153415041543121b0321050b49384918484b3b2534253215354b143b142b140b121b03210))).map Grid.toRows)
private def box19941_17_gram64_run0 : Option (Grid 12) := box19941_17_gram64_run0Rows.map Grid.ofRows
private theorem box19941_17_gram64_run0_eq : (box19941_17_gram63_left.bind (run row19941Orientation.signs 32 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b064306320321093b8b2532153b94395439243b052605265326032854153415041543121b0321050b49384918484b3b2534253215354b143b142b140b121b03210)) = box19941_17_gram64_run0 := by decide +kernel

private def box19941_17_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram64_run0.bind (run row19941Orientation.signs 20 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b0))).map Grid.toRows)
private def box19941_17_gram64_run32 : Option (Grid 12) := box19941_17_gram64_run32Rows.map Grid.ofRows
private theorem box19941_17_gram64_run32_eq : (box19941_17_gram64_run0.bind (run row19941Orientation.signs 20 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b0)) = box19941_17_gram64_run32 := by decide +kernel

private theorem box19941_17_gram64_run : box19941_17_gram63_left.bind (run row19941Orientation.signs 52 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b064306320321093b8b2532153b94395439243b052605265326032854153415041543121b0321050b49384918484b3b2534253215354b143b142b140b121b03210) = box19941_17_gram64_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b064306320321093b8b2532153b94395439243b052605265326032854153415041543121b0321050b49384918484b3b2534253215354b143b142b140b121b03210 box19941_17_gram64_run0_eq (box19941_17_gram64_run32_eq)

def box19941_17_gram64 : Tree 12 := .close 52 0x948084608640643064988695639480946094954390435362906286529532653240b18231903121b064306320321093b8b2532153b94395439243b052605265326032854153415041543121b0321050b49384918484b3b2534253215354b143b142b140b121b03210
private theorem box19941_17_gram64_checked : box19941_17_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram64_run (by decide +kernel)

private def box19941_17_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram63_right.bind (run row19941Orientation.signs 32 0x9342324093b842969276978587b3b9439543924372b142b1b7a121b064306320321075ba93b871b3b943605265326032a5b140b1b7a195418541a1b450b4938484b3914354b143b1))).map Grid.toRows)
private def box19941_17_gram65_run0 : Option (Grid 12) := box19941_17_gram65_run0Rows.map Grid.ofRows
private theorem box19941_17_gram65_run0_eq : (box19941_17_gram63_right.bind (run row19941Orientation.signs 32 0x9342324093b842969276978587b3b9439543924372b142b1b7a121b064306320321075ba93b871b3b943605265326032a5b140b1b7a195418541a1b450b4938484b3914354b143b1)) = box19941_17_gram65_run0 := by decide +kernel

private def box19941_17_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram65_run0.bind (run row19941Orientation.signs 4 0x9342324093b84296))).map Grid.toRows)
private def box19941_17_gram65_run32 : Option (Grid 12) := box19941_17_gram65_run32Rows.map Grid.ofRows
private theorem box19941_17_gram65_run32_eq : (box19941_17_gram65_run0.bind (run row19941Orientation.signs 4 0x9342324093b84296)) = box19941_17_gram65_run32 := by decide +kernel

private theorem box19941_17_gram65_run : box19941_17_gram63_right.bind (run row19941Orientation.signs 36 0x9342324093b842969276978587b3b9439543924372b142b1b7a121b064306320321075ba93b871b3b943605265326032a5b140b1b7a195418541a1b450b4938484b3914354b143b1) = box19941_17_gram65_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x9342324093b842969276978587b3b9439543924372b142b1b7a121b064306320321075ba93b871b3b943605265326032a5b140b1b7a195418541a1b450b4938484b3914354b143b1 box19941_17_gram65_run0_eq (box19941_17_gram65_run32_eq)

def box19941_17_gram65 : Tree 12 := .close 36 0x9342324093b842969276978587b3b9439543924372b142b1b7a121b064306320321075ba93b871b3b943605265326032a5b140b1b7a195418541a1b450b4938484b3914354b143b1
private theorem box19941_17_gram65_checked : box19941_17_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram65_run (by decide +kernel)

def box19941_17_gram63 : Tree 12 := .split 15 0xb05221b0b2533210215321b063203210b052803121b0b21081b3b731b031 4 11 (57337508458918) box19941_17_gram64 box19941_17_gram65
private theorem box19941_17_gram63_checked : box19941_17_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram62_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram63_run box19941_17_gram63_left_eq box19941_17_gram63_right_eq box19941_17_gram64_checked box19941_17_gram65_checked

private def box19941_17_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram62_right.bind (run row19941Orientation.signs 10 0x536232102153653253b1534143b553b454b143b1))).map Grid.toRows)
private def box19941_17_gram66_run0 : Option (Grid 12) := box19941_17_gram66_run0Rows.map Grid.ofRows
private theorem box19941_17_gram66_run0_eq : (box19941_17_gram62_right.bind (run row19941Orientation.signs 10 0x536232102153653253b1534143b553b454b143b1)) = box19941_17_gram66_run0 := by decide +kernel

private theorem box19941_17_gram66_run : box19941_17_gram62_right.bind (run row19941Orientation.signs 10 0x536232102153653253b1534143b553b454b143b1) = box19941_17_gram66_run0 :=
  box19941_17_gram66_run0_eq

def box19941_17_gram66 : Tree 12 := .close 10 0x536232102153653253b1534143b553b454b143b1
private theorem box19941_17_gram66_checked : box19941_17_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram62_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram66_run (by decide +kernel)

def box19941_17_gram62 : Tree 12 := .split 4 0x8143543184b343b1 1 11 (34295154944766) box19941_17_gram63 box19941_17_gram66
private theorem box19941_17_gram62_checked : box19941_17_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram56_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram62_run box19941_17_gram62_left_eq box19941_17_gram62_right_eq box19941_17_gram63_checked box19941_17_gram66_checked

def box19941_17_gram56 : Tree 12 := .split 2 0x437174b1 3 11 (-126464569001376) box19941_17_gram57 box19941_17_gram62
private theorem box19941_17_gram56_checked : box19941_17_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram48_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram56_run box19941_17_gram56_left_eq box19941_17_gram56_right_eq box19941_17_gram57_checked box19941_17_gram62_checked

def box19941_17_gram48 : Tree 12 := .split 4 0x4371b05274b1b251 4 11 (45816331701842) box19941_17_gram49 box19941_17_gram56
theorem box19941_17_gram48_checked : box19941_17_gram48.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram47_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram48_run box19941_17_gram48_left_eq box19941_17_gram48_right_eq box19941_17_gram49_checked box19941_17_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
