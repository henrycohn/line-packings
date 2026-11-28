module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box10.Bounds

/-! # Gram checks for row 19941 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_10_gram51_run : box19941_10_gram19_right.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram19_right :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram19_right

private def box19941_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram19_right 0 0 3 11 (-135756195730785) false).map Grid.toRows)
private def box19941_10_gram51_left : Option (Grid 12) := box19941_10_gram51_leftRows.map Grid.ofRows
private theorem box19941_10_gram51_left_eq : splitChild? row19941Orientation.signs box19941_10_gram19_right 0 0 3 11 (-135756195730785) false = box19941_10_gram51_left := by decide +kernel

private def box19941_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram19_right 0 0 3 11 (-135756195730785) true).map Grid.toRows)
private def box19941_10_gram51_right : Option (Grid 12) := box19941_10_gram51_rightRows.map Grid.ofRows
private theorem box19941_10_gram51_right_eq : splitChild? row19941Orientation.signs box19941_10_gram19_right 0 0 3 11 (-135756195730785) true = box19941_10_gram51_right := by decide +kernel

private def box19941_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram51_left.bind (run row19941Orientation.signs 6 0x8173708193b887b381b3b731))).map Grid.toRows)
private def box19941_10_gram52_run0 : Option (Grid 12) := box19941_10_gram52_run0Rows.map Grid.ofRows
private theorem box19941_10_gram52_run0_eq : (box19941_10_gram51_left.bind (run row19941Orientation.signs 6 0x8173708193b887b381b3b731)) = box19941_10_gram52_run0 := by decide +kernel

private theorem box19941_10_gram52_run : box19941_10_gram51_left.bind (run row19941Orientation.signs 6 0x8173708193b887b381b3b731) = box19941_10_gram52_run0 :=
  box19941_10_gram52_run0_eq

private def box19941_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram52_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram52_left : Option (Grid 12) := box19941_10_gram52_leftRows.map Grid.ofRows
private theorem box19941_10_gram52_left_eq : splitChild? row19941Orientation.signs box19941_10_gram52_run0 0 0 4 11 (42338082536305) false = box19941_10_gram52_left := by decide +kernel

private def box19941_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram52_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram52_right : Option (Grid 12) := box19941_10_gram52_rightRows.map Grid.ofRows
private theorem box19941_10_gram52_right_eq : splitChild? row19941Orientation.signs box19941_10_gram52_run0 0 0 4 11 (42338082536305) true = box19941_10_gram52_right := by decide +kernel

private theorem box19941_10_gram53_run : box19941_10_gram52_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram52_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram52_left

private def box19941_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram52_left 0 0 1 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram53_left : Option (Grid 12) := box19941_10_gram53_leftRows.map Grid.ofRows
private theorem box19941_10_gram53_left_eq : splitChild? row19941Orientation.signs box19941_10_gram52_left 0 0 1 11 (54015346685615) false = box19941_10_gram53_left := by decide +kernel

private def box19941_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram52_left 0 0 1 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram53_right : Option (Grid 12) := box19941_10_gram53_rightRows.map Grid.ofRows
private theorem box19941_10_gram53_right_eq : splitChild? row19941Orientation.signs box19941_10_gram52_left 0 0 1 11 (54015346685615) true = box19941_10_gram53_right := by decide +kernel

private def box19941_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram53_left.bind (run row19941Orientation.signs 26 0xb671612060b46052653250b140b1b67163206120b073605270b150b1b07370b1b07370b14351b073b65274b154b1b251b051b731))).map Grid.toRows)
private def box19941_10_gram54_run0 : Option (Grid 12) := box19941_10_gram54_run0Rows.map Grid.ofRows
private theorem box19941_10_gram54_run0_eq : (box19941_10_gram53_left.bind (run row19941Orientation.signs 26 0xb671612060b46052653250b140b1b67163206120b073605270b150b1b07370b1b07370b14351b073b65274b154b1b251b051b731)) = box19941_10_gram54_run0 := by decide +kernel

private theorem box19941_10_gram54_run : box19941_10_gram53_left.bind (run row19941Orientation.signs 26 0xb671612060b46052653250b140b1b67163206120b073605270b150b1b07370b1b07370b14351b073b65274b154b1b251b051b731) = box19941_10_gram54_run0 :=
  box19941_10_gram54_run0_eq

private def box19941_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram54_run0 0 0 3 11 (-147433459880095) false).map Grid.toRows)
private def box19941_10_gram54_left : Option (Grid 12) := box19941_10_gram54_leftRows.map Grid.ofRows
private theorem box19941_10_gram54_left_eq : splitChild? row19941Orientation.signs box19941_10_gram54_run0 0 0 3 11 (-147433459880095) false = box19941_10_gram54_left := by decide +kernel

private def box19941_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram54_run0 0 0 3 11 (-147433459880095) true).map Grid.toRows)
private def box19941_10_gram54_right : Option (Grid 12) := box19941_10_gram54_rightRows.map Grid.ofRows
private theorem box19941_10_gram54_right_eq : splitChild? row19941Orientation.signs box19941_10_gram54_run0 0 0 3 11 (-147433459880095) true = box19941_10_gram54_right := by decide +kernel

private def box19941_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram54_left.bind (run row19941Orientation.signs 19 0x8130809490629231903160b491848173605250b140b1b67184b093b887b381b3b073b731b031))).map Grid.toRows)
private def box19941_10_gram55_run0 : Option (Grid 12) := box19941_10_gram55_run0Rows.map Grid.ofRows
private theorem box19941_10_gram55_run0_eq : (box19941_10_gram54_left.bind (run row19941Orientation.signs 19 0x8130809490629231903160b491848173605250b140b1b67184b093b887b381b3b073b731b031)) = box19941_10_gram55_run0 := by decide +kernel

private theorem box19941_10_gram55_run : box19941_10_gram54_left.bind (run row19941Orientation.signs 19 0x8130809490629231903160b491848173605250b140b1b67184b093b887b381b3b073b731b031) = box19941_10_gram55_run0 :=
  box19941_10_gram55_run0_eq

def box19941_10_gram55 : Tree 12 := .close 19 0x8130809490629231903160b491848173605250b140b1b67184b093b887b381b3b073b731b031
private theorem box19941_10_gram55_checked : box19941_10_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram55_run (by decide +kernel)

private def box19941_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram54_right.bind (run row19941Orientation.signs 32 0x8094906260529231652093b860b4b680b940907660b486949184976460526532b671904184b064b074306320612060b4918471838173605270b150b140b1b671b03184b0612060b487b381b3b073))).map Grid.toRows)
private def box19941_10_gram56_run0 : Option (Grid 12) := box19941_10_gram56_run0Rows.map Grid.ofRows
private theorem box19941_10_gram56_run0_eq : (box19941_10_gram54_right.bind (run row19941Orientation.signs 32 0x8094906260529231652093b860b4b680b940907660b486949184976460526532b671904184b064b074306320612060b4918471838173605270b150b140b1b671b03184b0612060b487b381b3b073)) = box19941_10_gram56_run0 := by decide +kernel

private def box19941_10_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram56_run0.bind (run row19941Orientation.signs 7 0x8094906260529231652093b860b4))).map Grid.toRows)
private def box19941_10_gram56_run32 : Option (Grid 12) := box19941_10_gram56_run32Rows.map Grid.ofRows
private theorem box19941_10_gram56_run32_eq : (box19941_10_gram56_run0.bind (run row19941Orientation.signs 7 0x8094906260529231652093b860b4)) = box19941_10_gram56_run32 := by decide +kernel

private theorem box19941_10_gram56_run : box19941_10_gram54_right.bind (run row19941Orientation.signs 39 0x8094906260529231652093b860b4b680b940907660b486949184976460526532b671904184b064b074306320612060b4918471838173605270b150b140b1b671b03184b0612060b487b381b3b073) = box19941_10_gram56_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x8094906260529231652093b860b4b680b940907660b486949184976460526532b671904184b064b074306320612060b4918471838173605270b150b140b1b671b03184b0612060b487b381b3b073 box19941_10_gram56_run0_eq (box19941_10_gram56_run32_eq)

def box19941_10_gram56 : Tree 12 := .close 39 0x8094906260529231652093b860b4b680b940907660b486949184976460526532b671904184b064b074306320612060b4918471838173605270b150b140b1b671b03184b0612060b487b381b3b073
private theorem box19941_10_gram56_checked : box19941_10_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram56_run (by decide +kernel)

def box19941_10_gram54 : Tree 12 := .split 26 0xb671612060b46052653250b140b1b67163206120b073605270b150b1b07370b1b07370b14351b073b65274b154b1b251b051b731 3 11 (-147433459880095) box19941_10_gram55 box19941_10_gram56
private theorem box19941_10_gram54_checked : box19941_10_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram54_run box19941_10_gram54_left_eq box19941_10_gram54_right_eq box19941_10_gram55_checked box19941_10_gram56_checked

private def box19941_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram53_right.bind (run row19941Orientation.signs 17 0x653284b06320b073605270b150b140b1b07370b1708181b3b073b652b251b731b031))).map Grid.toRows)
private def box19941_10_gram57_run0 : Option (Grid 12) := box19941_10_gram57_run0Rows.map Grid.ofRows
private theorem box19941_10_gram57_run0_eq : (box19941_10_gram53_right.bind (run row19941Orientation.signs 17 0x653284b06320b073605270b150b140b1b07370b1708181b3b073b652b251b731b031)) = box19941_10_gram57_run0 := by decide +kernel

private theorem box19941_10_gram57_run : box19941_10_gram53_right.bind (run row19941Orientation.signs 17 0x653284b06320b073605270b150b140b1b07370b1708181b3b073b652b251b731b031) = box19941_10_gram57_run0 :=
  box19941_10_gram57_run0_eq

private def box19941_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram57_run0 0 0 3 11 (-147433459880095) false).map Grid.toRows)
private def box19941_10_gram57_left : Option (Grid 12) := box19941_10_gram57_leftRows.map Grid.ofRows
private theorem box19941_10_gram57_left_eq : splitChild? row19941Orientation.signs box19941_10_gram57_run0 0 0 3 11 (-147433459880095) false = box19941_10_gram57_left := by decide +kernel

private def box19941_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram57_run0 0 0 3 11 (-147433459880095) true).map Grid.toRows)
private def box19941_10_gram57_right : Option (Grid 12) := box19941_10_gram57_rightRows.map Grid.ofRows
private theorem box19941_10_gram57_right_eq : splitChild? row19941Orientation.signs box19941_10_gram57_run0 0 0 3 11 (-147433459880095) true = box19941_10_gram57_right := by decide +kernel

private def box19941_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram57_left.bind (run row19941Orientation.signs 27 0x809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215353b143b1b971b671b731b031))).map Grid.toRows)
private def box19941_10_gram58_run0 : Option (Grid 12) := box19941_10_gram58_run0Rows.map Grid.ofRows
private theorem box19941_10_gram58_run0_eq : (box19941_10_gram57_left.bind (run row19941Orientation.signs 27 0x809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215353b143b1b971b671b731b031)) = box19941_10_gram58_run0 := by decide +kernel

private theorem box19941_10_gram58_run : box19941_10_gram57_left.bind (run row19941Orientation.signs 27 0x809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215353b143b1b971b671b731b031) = box19941_10_gram58_run0 :=
  box19941_10_gram58_run0_eq

def box19941_10_gram58 : Tree 12 := .close 27 0x809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215353b143b1b971b671b731b031
private theorem box19941_10_gram58_checked : box19941_10_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram58_run (by decide +kernel)

private def box19941_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram57_right.bind (run row19941Orientation.signs 20 0x80949062923193b8b9409062923160b49184903184b091848173605250b140b1b67187b381b3b073))).map Grid.toRows)
private def box19941_10_gram59_run0 : Option (Grid 12) := box19941_10_gram59_run0Rows.map Grid.ofRows
private theorem box19941_10_gram59_run0_eq : (box19941_10_gram57_right.bind (run row19941Orientation.signs 20 0x80949062923193b8b9409062923160b49184903184b091848173605250b140b1b67187b381b3b073)) = box19941_10_gram59_run0 := by decide +kernel

private theorem box19941_10_gram59_run : box19941_10_gram57_right.bind (run row19941Orientation.signs 20 0x80949062923193b8b9409062923160b49184903184b091848173605250b140b1b67187b381b3b073) = box19941_10_gram59_run0 :=
  box19941_10_gram59_run0_eq

def box19941_10_gram59 : Tree 12 := .close 20 0x80949062923193b8b9409062923160b49184903184b091848173605250b140b1b67187b381b3b073
private theorem box19941_10_gram59_checked : box19941_10_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram59_run (by decide +kernel)

def box19941_10_gram57 : Tree 12 := .split 17 0x653284b06320b073605270b150b140b1b07370b1708181b3b073b652b251b731b031 3 11 (-147433459880095) box19941_10_gram58 box19941_10_gram59
private theorem box19941_10_gram57_checked : box19941_10_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram57_run box19941_10_gram57_left_eq box19941_10_gram57_right_eq box19941_10_gram58_checked box19941_10_gram59_checked

def box19941_10_gram53 : Tree 12 := .split 0 0x0 1 11 (54015346685615) box19941_10_gram54 box19941_10_gram57
private theorem box19941_10_gram53_checked : box19941_10_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram53_run box19941_10_gram53_left_eq box19941_10_gram53_right_eq box19941_10_gram54_checked box19941_10_gram57_checked

private def box19941_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram52_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_10_gram60_run0 : Option (Grid 12) := box19941_10_gram60_run0Rows.map Grid.ofRows
private theorem box19941_10_gram60_run0_eq : (box19941_10_gram52_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_10_gram60_run0 := by decide +kernel

private theorem box19941_10_gram60_run : box19941_10_gram52_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_10_gram60_run0 :=
  box19941_10_gram60_run0_eq

private def box19941_10_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram60_run0 0 0 1 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram60_left : Option (Grid 12) := box19941_10_gram60_leftRows.map Grid.ofRows
private theorem box19941_10_gram60_left_eq : splitChild? row19941Orientation.signs box19941_10_gram60_run0 0 0 1 11 (54015346685615) false = box19941_10_gram60_left := by decide +kernel

private def box19941_10_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram60_run0 0 0 1 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram60_right : Option (Grid 12) := box19941_10_gram60_rightRows.map Grid.ofRows
private theorem box19941_10_gram60_right_eq : splitChild? row19941Orientation.signs box19941_10_gram60_run0 0 0 1 11 (54015346685615) true = box19941_10_gram60_right := by decide +kernel

private def box19941_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram60_left.bind (run row19941Orientation.signs 9 0xa7b1b7a1b74174ba71baa1b4b7a474b1b741))).map Grid.toRows)
private def box19941_10_gram61_run0 : Option (Grid 12) := box19941_10_gram61_run0Rows.map Grid.ofRows
private theorem box19941_10_gram61_run0_eq : (box19941_10_gram60_left.bind (run row19941Orientation.signs 9 0xa7b1b7a1b74174ba71baa1b4b7a474b1b741)) = box19941_10_gram61_run0 := by decide +kernel

private theorem box19941_10_gram61_run : box19941_10_gram60_left.bind (run row19941Orientation.signs 9 0xa7b1b7a1b74174ba71baa1b4b7a474b1b741) = box19941_10_gram61_run0 :=
  box19941_10_gram61_run0_eq

def box19941_10_gram61 : Tree 12 := .close 9 0xa7b1b7a1b74174ba71baa1b4b7a474b1b741
private theorem box19941_10_gram61_checked : box19941_10_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram60_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram61_run (by decide +kernel)

private def box19941_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram60_right.bind (run row19941Orientation.signs 10 0xb1a7b7a4a17474bab74174ba71baa1b474b1b731))).map Grid.toRows)
private def box19941_10_gram62_run0 : Option (Grid 12) := box19941_10_gram62_run0Rows.map Grid.ofRows
private theorem box19941_10_gram62_run0_eq : (box19941_10_gram60_right.bind (run row19941Orientation.signs 10 0xb1a7b7a4a17474bab74174ba71baa1b474b1b731)) = box19941_10_gram62_run0 := by decide +kernel

private theorem box19941_10_gram62_run : box19941_10_gram60_right.bind (run row19941Orientation.signs 10 0xb1a7b7a4a17474bab74174ba71baa1b474b1b731) = box19941_10_gram62_run0 :=
  box19941_10_gram62_run0_eq

def box19941_10_gram62 : Tree 12 := .close 10 0xb1a7b7a4a17474bab74174ba71baa1b474b1b731
private theorem box19941_10_gram62_checked : box19941_10_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram62_run (by decide +kernel)

def box19941_10_gram60 : Tree 12 := .split 1 0x74ba 1 11 (54015346685615) box19941_10_gram61 box19941_10_gram62
private theorem box19941_10_gram60_checked : box19941_10_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram52_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram60_run box19941_10_gram60_left_eq box19941_10_gram60_right_eq box19941_10_gram61_checked box19941_10_gram62_checked

def box19941_10_gram52 : Tree 12 := .split 6 0x8173708193b887b381b3b731 4 11 (42338082536305) box19941_10_gram53 box19941_10_gram60
private theorem box19941_10_gram52_checked : box19941_10_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram52_run box19941_10_gram52_left_eq box19941_10_gram52_right_eq box19941_10_gram53_checked box19941_10_gram60_checked

private def box19941_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram51_right.bind (run row19941Orientation.signs 2 0x708387b3))).map Grid.toRows)
private def box19941_10_gram63_run0 : Option (Grid 12) := box19941_10_gram63_run0Rows.map Grid.ofRows
private theorem box19941_10_gram63_run0_eq : (box19941_10_gram51_right.bind (run row19941Orientation.signs 2 0x708387b3)) = box19941_10_gram63_run0 := by decide +kernel

private theorem box19941_10_gram63_run : box19941_10_gram51_right.bind (run row19941Orientation.signs 2 0x708387b3) = box19941_10_gram63_run0 :=
  box19941_10_gram63_run0_eq

private def box19941_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram63_run0 0 0 4 11 (42338082536305) false).map Grid.toRows)
private def box19941_10_gram63_left : Option (Grid 12) := box19941_10_gram63_leftRows.map Grid.ofRows
private theorem box19941_10_gram63_left_eq : splitChild? row19941Orientation.signs box19941_10_gram63_run0 0 0 4 11 (42338082536305) false = box19941_10_gram63_left := by decide +kernel

private def box19941_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram63_run0 0 0 4 11 (42338082536305) true).map Grid.toRows)
private def box19941_10_gram63_right : Option (Grid 12) := box19941_10_gram63_rightRows.map Grid.ofRows
private theorem box19941_10_gram63_right_eq : splitChild? row19941Orientation.signs box19941_10_gram63_run0 0 0 4 11 (42338082536305) true = box19941_10_gram63_right := by decide +kernel

private theorem box19941_10_gram64_run : box19941_10_gram63_left.bind (run row19941Orientation.signs 0 0x0) = box19941_10_gram63_left :=
  run_from_zero row19941Orientation.signs 0 box19941_10_gram63_left

private def box19941_10_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram63_left 0 0 1 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram64_left : Option (Grid 12) := box19941_10_gram64_leftRows.map Grid.ofRows
private theorem box19941_10_gram64_left_eq : splitChild? row19941Orientation.signs box19941_10_gram63_left 0 0 1 11 (54015346685615) false = box19941_10_gram64_left := by decide +kernel

private def box19941_10_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram63_left 0 0 1 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram64_right : Option (Grid 12) := box19941_10_gram64_rightRows.map Grid.ofRows
private theorem box19941_10_gram64_right_eq : splitChild? row19941Orientation.signs box19941_10_gram63_left 0 0 1 11 (54015346685615) true = box19941_10_gram64_right := by decide +kernel

private def box19941_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram64_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051))).map Grid.toRows)
private def box19941_10_gram65_run0 : Option (Grid 12) := box19941_10_gram65_run0Rows.map Grid.ofRows
private theorem box19941_10_gram65_run0_eq : (box19941_10_gram64_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051)) = box19941_10_gram65_run0 := by decide +kernel

private theorem box19941_10_gram65_run : box19941_10_gram64_left.bind (run row19941Orientation.signs 4 0xb65254b1b251b051) = box19941_10_gram65_run0 :=
  box19941_10_gram65_run0_eq

private def box19941_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram65_run0 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram65_left : Option (Grid 12) := box19941_10_gram65_leftRows.map Grid.ofRows
private theorem box19941_10_gram65_left_eq : splitChild? row19941Orientation.signs box19941_10_gram65_run0 0 0 3 11 (-124078931581475) false = box19941_10_gram65_left := by decide +kernel

private def box19941_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram65_run0 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram65_right : Option (Grid 12) := box19941_10_gram65_rightRows.map Grid.ofRows
private theorem box19941_10_gram65_right_eq : splitChild? row19941Orientation.signs box19941_10_gram65_run0 0 0 3 11 (-124078931581475) true = box19941_10_gram65_right := by decide +kernel

private def box19941_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram65_left.bind (run row19941Orientation.signs 25 0x6350654063406530632060b46052653253b143b1b671635164b061b0b73053104310605270b150b140b1b031b073b671b731))).map Grid.toRows)
private def box19941_10_gram66_run0 : Option (Grid 12) := box19941_10_gram66_run0Rows.map Grid.ofRows
private theorem box19941_10_gram66_run0_eq : (box19941_10_gram65_left.bind (run row19941Orientation.signs 25 0x6350654063406530632060b46052653253b143b1b671635164b061b0b73053104310605270b150b140b1b031b073b671b731)) = box19941_10_gram66_run0 := by decide +kernel

private theorem box19941_10_gram66_run : box19941_10_gram65_left.bind (run row19941Orientation.signs 25 0x6350654063406530632060b46052653253b143b1b671635164b061b0b73053104310605270b150b140b1b031b073b671b731) = box19941_10_gram66_run0 :=
  box19941_10_gram66_run0_eq

def box19941_10_gram66 : Tree 12 := .close 25 0x6350654063406530632060b46052653253b143b1b671635164b061b0b73053104310605270b150b140b1b031b073b671b731
private theorem box19941_10_gram66_checked : box19941_10_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram66_run (by decide +kernel)

private def box19941_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram65_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_10_gram67_run0 : Option (Grid 12) := box19941_10_gram67_run0Rows.map Grid.ofRows
private theorem box19941_10_gram67_run0_eq : (box19941_10_gram65_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_10_gram67_run0 := by decide +kernel

private theorem box19941_10_gram67_run : box19941_10_gram65_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_10_gram67_run0 :=
  box19941_10_gram67_run0_eq

def box19941_10_gram67 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_10_gram67_checked : box19941_10_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram67_run (by decide +kernel)

def box19941_10_gram65 : Tree 12 := .split 4 0xb65254b1b251b051 3 11 (-124078931581475) box19941_10_gram66 box19941_10_gram67
private theorem box19941_10_gram65_checked : box19941_10_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram64_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram65_run box19941_10_gram65_left_eq box19941_10_gram65_right_eq box19941_10_gram66_checked box19941_10_gram67_checked

private def box19941_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram64_right.bind (run row19941Orientation.signs 8 0x705175baa5b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_10_gram68_run0 : Option (Grid 12) := box19941_10_gram68_run0Rows.map Grid.ofRows
private theorem box19941_10_gram68_run0_eq : (box19941_10_gram64_right.bind (run row19941Orientation.signs 8 0x705175baa5b4b65254b1b251b051b731)) = box19941_10_gram68_run0 := by decide +kernel

private theorem box19941_10_gram68_run : box19941_10_gram64_right.bind (run row19941Orientation.signs 8 0x705175baa5b4b65254b1b251b051b731) = box19941_10_gram68_run0 :=
  box19941_10_gram68_run0_eq

private def box19941_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram68_run0 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram68_left : Option (Grid 12) := box19941_10_gram68_leftRows.map Grid.ofRows
private theorem box19941_10_gram68_left_eq : splitChild? row19941Orientation.signs box19941_10_gram68_run0 0 0 3 11 (-124078931581475) false = box19941_10_gram68_left := by decide +kernel

private def box19941_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram68_run0 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram68_right : Option (Grid 12) := box19941_10_gram68_rightRows.map Grid.ofRows
private theorem box19941_10_gram68_right_eq : splitChild? row19941Orientation.signs box19941_10_gram68_run0 0 0 3 11 (-124078931581475) true = box19941_10_gram68_right := by decide +kernel

private def box19941_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram68_left.bind (run row19941Orientation.signs 32 0x6094908490626052653263519231903161b0b68060b4869493849184605243b1b67184b064b081b0b7306520431080b3605270b150b140b1b671b031b073708187b381b3))).map Grid.toRows)
private def box19941_10_gram69_run0 : Option (Grid 12) := box19941_10_gram69_run0Rows.map Grid.ofRows
private theorem box19941_10_gram69_run0_eq : (box19941_10_gram68_left.bind (run row19941Orientation.signs 32 0x6094908490626052653263519231903161b0b68060b4869493849184605243b1b67184b064b081b0b7306520431080b3605270b150b140b1b671b031b073708187b381b3)) = box19941_10_gram69_run0 := by decide +kernel

private def box19941_10_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram69_run0.bind (run row19941Orientation.signs 2 0x60949084))).map Grid.toRows)
private def box19941_10_gram69_run32 : Option (Grid 12) := box19941_10_gram69_run32Rows.map Grid.ofRows
private theorem box19941_10_gram69_run32_eq : (box19941_10_gram69_run0.bind (run row19941Orientation.signs 2 0x60949084)) = box19941_10_gram69_run32 := by decide +kernel

private theorem box19941_10_gram69_run : box19941_10_gram68_left.bind (run row19941Orientation.signs 34 0x6094908490626052653263519231903161b0b68060b4869493849184605243b1b67184b064b081b0b7306520431080b3605270b150b140b1b671b031b073708187b381b3) = box19941_10_gram69_run32 :=
  run_from_eq row19941Orientation.signs 32 2 0x6094908490626052653263519231903161b0b68060b4869493849184605243b1b67184b064b081b0b7306520431080b3605270b150b140b1b671b031b073708187b381b3 box19941_10_gram69_run0_eq (box19941_10_gram69_run32_eq)

def box19941_10_gram69 : Tree 12 := .close 34 0x6094908490626052653263519231903161b0b68060b4869493849184605243b1b67184b064b081b0b7306520431080b3605270b150b140b1b671b031b073708187b381b3
private theorem box19941_10_gram69_checked : box19941_10_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram68_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram69_run (by decide +kernel)

private def box19941_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram68_right.bind (run row19941Orientation.signs 3 0x10b3b031b073))).map Grid.toRows)
private def box19941_10_gram70_run0 : Option (Grid 12) := box19941_10_gram70_run0Rows.map Grid.ofRows
private theorem box19941_10_gram70_run0_eq : (box19941_10_gram68_right.bind (run row19941Orientation.signs 3 0x10b3b031b073)) = box19941_10_gram70_run0 := by decide +kernel

private theorem box19941_10_gram70_run : box19941_10_gram68_right.bind (run row19941Orientation.signs 3 0x10b3b031b073) = box19941_10_gram70_run0 :=
  box19941_10_gram70_run0_eq

def box19941_10_gram70 : Tree 12 := .close 3 0x10b3b031b073
private theorem box19941_10_gram70_checked : box19941_10_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram68_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram70_run (by decide +kernel)

def box19941_10_gram68 : Tree 12 := .split 8 0x705175baa5b4b65254b1b251b051b731 3 11 (-124078931581475) box19941_10_gram69 box19941_10_gram70
private theorem box19941_10_gram68_checked : box19941_10_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram64_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram68_run box19941_10_gram68_left_eq box19941_10_gram68_right_eq box19941_10_gram69_checked box19941_10_gram70_checked

def box19941_10_gram64 : Tree 12 := .split 0 0x0 1 11 (54015346685615) box19941_10_gram65 box19941_10_gram68
private theorem box19941_10_gram64_checked : box19941_10_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram63_left = true :=
  Tree.checkToFrom_split_eq box19941_10_gram64_run box19941_10_gram64_left_eq box19941_10_gram64_right_eq box19941_10_gram65_checked box19941_10_gram68_checked

private def box19941_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram63_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_10_gram71_run0 : Option (Grid 12) := box19941_10_gram71_run0Rows.map Grid.ofRows
private theorem box19941_10_gram71_run0_eq : (box19941_10_gram63_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_10_gram71_run0 := by decide +kernel

private theorem box19941_10_gram71_run : box19941_10_gram63_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_10_gram71_run0 :=
  box19941_10_gram71_run0_eq

private def box19941_10_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram71_run0 0 0 1 11 (54015346685615) false).map Grid.toRows)
private def box19941_10_gram71_left : Option (Grid 12) := box19941_10_gram71_leftRows.map Grid.ofRows
private theorem box19941_10_gram71_left_eq : splitChild? row19941Orientation.signs box19941_10_gram71_run0 0 0 1 11 (54015346685615) false = box19941_10_gram71_left := by decide +kernel

private def box19941_10_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram71_run0 0 0 1 11 (54015346685615) true).map Grid.toRows)
private def box19941_10_gram71_right : Option (Grid 12) := box19941_10_gram71_rightRows.map Grid.ofRows
private theorem box19941_10_gram71_right_eq : splitChild? row19941Orientation.signs box19941_10_gram71_run0 0 0 1 11 (54015346685615) true = box19941_10_gram71_right := by decide +kernel

private def box19941_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram71_left.bind (run row19941Orientation.signs 26 0x5362634064306320321021536052653253b143b1435121506320b3105310605250b140b1b031b073705175baa5b154b1b051b731))).map Grid.toRows)
private def box19941_10_gram72_run0 : Option (Grid 12) := box19941_10_gram72_run0Rows.map Grid.ofRows
private theorem box19941_10_gram72_run0_eq : (box19941_10_gram71_left.bind (run row19941Orientation.signs 26 0x5362634064306320321021536052653253b143b1435121506320b3105310605250b140b1b031b073705175baa5b154b1b051b731)) = box19941_10_gram72_run0 := by decide +kernel

private theorem box19941_10_gram72_run : box19941_10_gram71_left.bind (run row19941Orientation.signs 26 0x5362634064306320321021536052653253b143b1435121506320b3105310605250b140b1b031b073705175baa5b154b1b051b731) = box19941_10_gram72_run0 :=
  box19941_10_gram72_run0_eq

def box19941_10_gram72 : Tree 12 := .close 26 0x5362634064306320321021536052653253b143b1435121506320b3105310605250b140b1b031b073705175baa5b154b1b051b731
private theorem box19941_10_gram72_checked : box19941_10_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram71_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram72_run (by decide +kernel)

private def box19941_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram71_right.bind (run row19941Orientation.signs 15 0x65326320b073605270b150b1b073705175bab652a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_10_gram73_run0 : Option (Grid 12) := box19941_10_gram73_run0Rows.map Grid.ofRows
private theorem box19941_10_gram73_run0_eq : (box19941_10_gram71_right.bind (run row19941Orientation.signs 15 0x65326320b073605270b150b1b073705175bab652a5b154b1b251b051b731)) = box19941_10_gram73_run0 := by decide +kernel

private theorem box19941_10_gram73_run : box19941_10_gram71_right.bind (run row19941Orientation.signs 15 0x65326320b073605270b150b1b073705175bab652a5b154b1b251b051b731) = box19941_10_gram73_run0 :=
  box19941_10_gram73_run0_eq

private def box19941_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram73_run0 0 0 3 11 (-124078931581475) false).map Grid.toRows)
private def box19941_10_gram73_left : Option (Grid 12) := box19941_10_gram73_leftRows.map Grid.ofRows
private theorem box19941_10_gram73_left_eq : splitChild? row19941Orientation.signs box19941_10_gram73_run0 0 0 3 11 (-124078931581475) false = box19941_10_gram73_left := by decide +kernel

private def box19941_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_10_gram73_run0 0 0 3 11 (-124078931581475) true).map Grid.toRows)
private def box19941_10_gram73_right : Option (Grid 12) := box19941_10_gram73_rightRows.map Grid.ofRows
private theorem box19941_10_gram73_right_eq : splitChild? row19941Orientation.signs box19941_10_gram73_run0 0 0 3 11 (-124078931581475) true = box19941_10_gram73_right := by decide +kernel

private def box19941_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram73_left.bind (run row19941Orientation.signs 16 0x6052654060b460526532b67164b061b0632071ba605250b140b1b671b731b031))).map Grid.toRows)
private def box19941_10_gram74_run0 : Option (Grid 12) := box19941_10_gram74_run0Rows.map Grid.ofRows
private theorem box19941_10_gram74_run0_eq : (box19941_10_gram73_left.bind (run row19941Orientation.signs 16 0x6052654060b460526532b67164b061b0632071ba605250b140b1b671b731b031)) = box19941_10_gram74_run0 := by decide +kernel

private theorem box19941_10_gram74_run : box19941_10_gram73_left.bind (run row19941Orientation.signs 16 0x6052654060b460526532b67164b061b0632071ba605250b140b1b671b731b031) = box19941_10_gram74_run0 :=
  box19941_10_gram74_run0_eq

def box19941_10_gram74 : Tree 12 := .close 16 0x6052654060b460526532b67164b061b0632071ba605250b140b1b671b731b031
private theorem box19941_10_gram74_checked : box19941_10_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box19941_10_gram74_run (by decide +kernel)

private def box19941_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_10_gram73_right.bind (run row19941Orientation.signs 2 0x10b3b031))).map Grid.toRows)
private def box19941_10_gram75_run0 : Option (Grid 12) := box19941_10_gram75_run0Rows.map Grid.ofRows
private theorem box19941_10_gram75_run0_eq : (box19941_10_gram73_right.bind (run row19941Orientation.signs 2 0x10b3b031)) = box19941_10_gram75_run0 := by decide +kernel

private theorem box19941_10_gram75_run : box19941_10_gram73_right.bind (run row19941Orientation.signs 2 0x10b3b031) = box19941_10_gram75_run0 :=
  box19941_10_gram75_run0_eq

def box19941_10_gram75 : Tree 12 := .close 2 0x10b3b031
private theorem box19941_10_gram75_checked : box19941_10_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box19941_10_gram75_run (by decide +kernel)

def box19941_10_gram73 : Tree 12 := .split 15 0x65326320b073605270b150b1b073705175bab652a5b154b1b251b051b731 3 11 (-124078931581475) box19941_10_gram74 box19941_10_gram75
private theorem box19941_10_gram73_checked : box19941_10_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram73_run box19941_10_gram73_left_eq box19941_10_gram73_right_eq box19941_10_gram74_checked box19941_10_gram75_checked

def box19941_10_gram71 : Tree 12 := .split 1 0xa1b4 1 11 (54015346685615) box19941_10_gram72 box19941_10_gram73
private theorem box19941_10_gram71_checked : box19941_10_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram63_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram71_run box19941_10_gram71_left_eq box19941_10_gram71_right_eq box19941_10_gram72_checked box19941_10_gram73_checked

def box19941_10_gram63 : Tree 12 := .split 2 0x708387b3 4 11 (42338082536305) box19941_10_gram64 box19941_10_gram71
private theorem box19941_10_gram63_checked : box19941_10_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram63_run box19941_10_gram63_left_eq box19941_10_gram63_right_eq box19941_10_gram64_checked box19941_10_gram71_checked

def box19941_10_gram51 : Tree 12 := .split 0 0x0 3 11 (-135756195730785) box19941_10_gram52 box19941_10_gram63
theorem box19941_10_gram51_checked : box19941_10_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_10_gram51_run box19941_10_gram51_left_eq box19941_10_gram51_right_eq box19941_10_gram52_checked box19941_10_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
