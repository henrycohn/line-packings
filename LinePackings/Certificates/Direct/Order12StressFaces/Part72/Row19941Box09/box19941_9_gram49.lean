module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box09.Bounds

/-! # Gram checks for row 19941 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_9_gram49_run : box19941_9_gram19_right.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram19_right :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram19_right

private def box19941_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram19_right 0 0 3 11 (-135438415910918) false).map Grid.toRows)
private def box19941_9_gram49_left : Option (Grid 12) := box19941_9_gram49_leftRows.map Grid.ofRows
private theorem box19941_9_gram49_left_eq : splitChild? row19941Orientation.signs box19941_9_gram19_right 0 0 3 11 (-135438415910918) false = box19941_9_gram49_left := by decide +kernel

private def box19941_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram19_right 0 0 3 11 (-135438415910918) true).map Grid.toRows)
private def box19941_9_gram49_right : Option (Grid 12) := box19941_9_gram49_rightRows.map Grid.ofRows
private theorem box19941_9_gram49_right_eq : splitChild? row19941Orientation.signs box19941_9_gram19_right 0 0 3 11 (-135438415910918) true = box19941_9_gram49_right := by decide +kernel

private def box19941_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram49_left.bind (run row19941Orientation.signs 6 0x8173708193b887b381b3b731))).map Grid.toRows)
private def box19941_9_gram50_run0 : Option (Grid 12) := box19941_9_gram50_run0Rows.map Grid.ofRows
private theorem box19941_9_gram50_run0_eq : (box19941_9_gram49_left.bind (run row19941Orientation.signs 6 0x8173708193b887b381b3b731)) = box19941_9_gram50_run0 := by decide +kernel

private theorem box19941_9_gram50_run : box19941_9_gram49_left.bind (run row19941Orientation.signs 6 0x8173708193b887b381b3b731) = box19941_9_gram50_run0 :=
  box19941_9_gram50_run0_eq

private def box19941_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram50_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram50_left : Option (Grid 12) := box19941_9_gram50_leftRows.map Grid.ofRows
private theorem box19941_9_gram50_left_eq : splitChild? row19941Orientation.signs box19941_9_gram50_run0 0 0 4 11 (41842886894570) false = box19941_9_gram50_left := by decide +kernel

private def box19941_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram50_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram50_right : Option (Grid 12) := box19941_9_gram50_rightRows.map Grid.ofRows
private theorem box19941_9_gram50_right_eq : splitChild? row19941Orientation.signs box19941_9_gram50_run0 0 0 4 11 (41842886894570) true = box19941_9_gram50_right := by decide +kernel

private theorem box19941_9_gram51_run : box19941_9_gram50_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram50_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram50_left

private def box19941_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram50_left 0 0 1 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram51_left : Option (Grid 12) := box19941_9_gram51_leftRows.map Grid.ofRows
private theorem box19941_9_gram51_left_eq : splitChild? row19941Orientation.signs box19941_9_gram50_left 0 0 1 11 (53542328021613) false = box19941_9_gram51_left := by decide +kernel

private def box19941_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram50_left 0 0 1 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram51_right : Option (Grid 12) := box19941_9_gram51_rightRows.map Grid.ofRows
private theorem box19941_9_gram51_right_eq : splitChild? row19941Orientation.signs box19941_9_gram50_left 0 0 1 11 (53542328021613) true = box19941_9_gram51_right := by decide +kernel

private def box19941_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram51_left.bind (run row19941Orientation.signs 16 0xb07365326320605270b150b140b1b07370b1b073b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_9_gram52_run0 : Option (Grid 12) := box19941_9_gram52_run0Rows.map Grid.ofRows
private theorem box19941_9_gram52_run0_eq : (box19941_9_gram51_left.bind (run row19941Orientation.signs 16 0xb07365326320605270b150b140b1b07370b1b073b65254b1b671b251b051b731)) = box19941_9_gram52_run0 := by decide +kernel

private theorem box19941_9_gram52_run : box19941_9_gram51_left.bind (run row19941Orientation.signs 16 0xb07365326320605270b150b140b1b07370b1b073b65254b1b671b251b051b731) = box19941_9_gram52_run0 :=
  box19941_9_gram52_run0_eq

private def box19941_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram52_run0 0 0 3 11 (-147137857037961) false).map Grid.toRows)
private def box19941_9_gram52_left : Option (Grid 12) := box19941_9_gram52_leftRows.map Grid.ofRows
private theorem box19941_9_gram52_left_eq : splitChild? row19941Orientation.signs box19941_9_gram52_run0 0 0 3 11 (-147137857037961) false = box19941_9_gram52_left := by decide +kernel

private def box19941_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram52_run0 0 0 3 11 (-147137857037961) true).map Grid.toRows)
private def box19941_9_gram52_right : Option (Grid 12) := box19941_9_gram52_rightRows.map Grid.ofRows
private theorem box19941_9_gram52_right_eq : splitChild? row19941Orientation.signs box19941_9_gram52_run0 0 0 3 11 (-147137857037961) true = box19941_9_gram52_right := by decide +kernel

private def box19941_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram52_left.bind (run row19941Orientation.signs 20 0x8130809490629231903184b060b491848173605250b140b1b67184b093b887b381b3b073b731b031))).map Grid.toRows)
private def box19941_9_gram53_run0 : Option (Grid 12) := box19941_9_gram53_run0Rows.map Grid.ofRows
private theorem box19941_9_gram53_run0_eq : (box19941_9_gram52_left.bind (run row19941Orientation.signs 20 0x8130809490629231903184b060b491848173605250b140b1b67184b093b887b381b3b073b731b031)) = box19941_9_gram53_run0 := by decide +kernel

private theorem box19941_9_gram53_run : box19941_9_gram52_left.bind (run row19941Orientation.signs 20 0x8130809490629231903184b060b491848173605250b140b1b67184b093b887b381b3b073b731b031) = box19941_9_gram53_run0 :=
  box19941_9_gram53_run0_eq

def box19941_9_gram53 : Tree 12 := .close 20 0x8130809490629231903184b060b491848173605250b140b1b67184b093b887b381b3b073b731b031
private theorem box19941_9_gram53_checked : box19941_9_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram53_run (by decide +kernel)

private def box19941_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram52_right.bind (run row19941Orientation.signs 31 0x65406530631061b460b4b05450626052653260b16351534164b061b0b68061b486946052653243b1b67184b064b063206120431060b4605250b140b1b031))).map Grid.toRows)
private def box19941_9_gram54_run0 : Option (Grid 12) := box19941_9_gram54_run0Rows.map Grid.ofRows
private theorem box19941_9_gram54_run0_eq : (box19941_9_gram52_right.bind (run row19941Orientation.signs 31 0x65406530631061b460b4b05450626052653260b16351534164b061b0b68061b486946052653243b1b67184b064b063206120431060b4605250b140b1b031)) = box19941_9_gram54_run0 := by decide +kernel

private theorem box19941_9_gram54_run : box19941_9_gram52_right.bind (run row19941Orientation.signs 31 0x65406530631061b460b4b05450626052653260b16351534164b061b0b68061b486946052653243b1b67184b064b063206120431060b4605250b140b1b031) = box19941_9_gram54_run0 :=
  box19941_9_gram54_run0_eq

def box19941_9_gram54 : Tree 12 := .close 31 0x65406530631061b460b4b05450626052653260b16351534164b061b0b68061b486946052653243b1b67184b064b063206120431060b4605250b140b1b031
private theorem box19941_9_gram54_checked : box19941_9_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram54_run (by decide +kernel)

def box19941_9_gram52 : Tree 12 := .split 16 0xb07365326320605270b150b140b1b07370b1b073b65254b1b671b251b051b731 3 11 (-147137857037961) box19941_9_gram53 box19941_9_gram54
private theorem box19941_9_gram52_checked : box19941_9_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram52_run box19941_9_gram52_left_eq box19941_9_gram52_right_eq box19941_9_gram53_checked box19941_9_gram54_checked

private def box19941_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram51_right.bind (run row19941Orientation.signs 21 0x6052653250b140b184b06320b073605270b150b140b17183b07370b1708181b3b073b652b251b051b731))).map Grid.toRows)
private def box19941_9_gram55_run0 : Option (Grid 12) := box19941_9_gram55_run0Rows.map Grid.ofRows
private theorem box19941_9_gram55_run0_eq : (box19941_9_gram51_right.bind (run row19941Orientation.signs 21 0x6052653250b140b184b06320b073605270b150b140b17183b07370b1708181b3b073b652b251b051b731)) = box19941_9_gram55_run0 := by decide +kernel

private theorem box19941_9_gram55_run : box19941_9_gram51_right.bind (run row19941Orientation.signs 21 0x6052653250b140b184b06320b073605270b150b140b17183b07370b1708181b3b073b652b251b051b731) = box19941_9_gram55_run0 :=
  box19941_9_gram55_run0_eq

private def box19941_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram55_run0 0 0 3 11 (-147137857037961) false).map Grid.toRows)
private def box19941_9_gram55_left : Option (Grid 12) := box19941_9_gram55_leftRows.map Grid.ofRows
private theorem box19941_9_gram55_left_eq : splitChild? row19941Orientation.signs box19941_9_gram55_run0 0 0 3 11 (-147137857037961) false = box19941_9_gram55_left := by decide +kernel

private def box19941_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram55_run0 0 0 3 11 (-147137857037961) true).map Grid.toRows)
private def box19941_9_gram55_right : Option (Grid 12) := box19941_9_gram55_rightRows.map Grid.ofRows
private theorem box19941_9_gram55_right_eq : splitChild? row19941Orientation.signs box19941_9_gram55_run0 0 0 3 11 (-147137857037961) true = box19941_9_gram55_right := by decide +kernel

private def box19941_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram55_left.bind (run row19941Orientation.signs 30 0x4098809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b971b671b731b0316120))).map Grid.toRows)
private def box19941_9_gram56_run0 : Option (Grid 12) := box19941_9_gram56_run0Rows.map Grid.ofRows
private theorem box19941_9_gram56_run0_eq : (box19941_9_gram55_left.bind (run row19941Orientation.signs 30 0x4098809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b971b671b731b0316120)) = box19941_9_gram56_run0 := by decide +kernel

private theorem box19941_9_gram56_run : box19941_9_gram55_left.bind (run row19941Orientation.signs 30 0x4098809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b971b671b731b0316120) = box19941_9_gram56_run0 :=
  box19941_9_gram56_run0_eq

def box19941_9_gram56 : Tree 12 := .close 30 0x4098809480739062605250b140b192319031403184b02130321093b860b4918487b381b380b370b3b073215364b153b143b1b971b671b731b0316120
private theorem box19941_9_gram56_checked : box19941_9_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram56_run (by decide +kernel)

private def box19941_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram55_right.bind (run row19941Orientation.signs 17 0x80949062923193b8b94060b49062b67192319031918484b0605250b140b181b3b073))).map Grid.toRows)
private def box19941_9_gram57_run0 : Option (Grid 12) := box19941_9_gram57_run0Rows.map Grid.ofRows
private theorem box19941_9_gram57_run0_eq : (box19941_9_gram55_right.bind (run row19941Orientation.signs 17 0x80949062923193b8b94060b49062b67192319031918484b0605250b140b181b3b073)) = box19941_9_gram57_run0 := by decide +kernel

private theorem box19941_9_gram57_run : box19941_9_gram55_right.bind (run row19941Orientation.signs 17 0x80949062923193b8b94060b49062b67192319031918484b0605250b140b181b3b073) = box19941_9_gram57_run0 :=
  box19941_9_gram57_run0_eq

def box19941_9_gram57 : Tree 12 := .close 17 0x80949062923193b8b94060b49062b67192319031918484b0605250b140b181b3b073
private theorem box19941_9_gram57_checked : box19941_9_gram57.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram57_run (by decide +kernel)

def box19941_9_gram55 : Tree 12 := .split 21 0x6052653250b140b184b06320b073605270b150b140b17183b07370b1708181b3b073b652b251b051b731 3 11 (-147137857037961) box19941_9_gram56 box19941_9_gram57
private theorem box19941_9_gram55_checked : box19941_9_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram55_run box19941_9_gram55_left_eq box19941_9_gram55_right_eq box19941_9_gram56_checked box19941_9_gram57_checked

def box19941_9_gram51 : Tree 12 := .split 0 0x0 1 11 (53542328021613) box19941_9_gram52 box19941_9_gram55
private theorem box19941_9_gram51_checked : box19941_9_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram51_run box19941_9_gram51_left_eq box19941_9_gram51_right_eq box19941_9_gram52_checked box19941_9_gram55_checked

private def box19941_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram50_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_9_gram58_run0 : Option (Grid 12) := box19941_9_gram58_run0Rows.map Grid.ofRows
private theorem box19941_9_gram58_run0_eq : (box19941_9_gram50_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_9_gram58_run0 := by decide +kernel

private theorem box19941_9_gram58_run : box19941_9_gram50_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_9_gram58_run0 :=
  box19941_9_gram58_run0_eq

private def box19941_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram58_run0 0 0 1 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram58_left : Option (Grid 12) := box19941_9_gram58_leftRows.map Grid.ofRows
private theorem box19941_9_gram58_left_eq : splitChild? row19941Orientation.signs box19941_9_gram58_run0 0 0 1 11 (53542328021613) false = box19941_9_gram58_left := by decide +kernel

private def box19941_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram58_run0 0 0 1 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram58_right : Option (Grid 12) := box19941_9_gram58_rightRows.map Grid.ofRows
private theorem box19941_9_gram58_right_eq : splitChild? row19941Orientation.signs box19941_9_gram58_run0 0 0 1 11 (53542328021613) true = box19941_9_gram58_right := by decide +kernel

private def box19941_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram58_left.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b741))).map Grid.toRows)
private def box19941_9_gram59_run0 : Option (Grid 12) := box19941_9_gram59_run0Rows.map Grid.ofRows
private theorem box19941_9_gram59_run0_eq : (box19941_9_gram58_left.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b741)) = box19941_9_gram59_run0 := by decide +kernel

private theorem box19941_9_gram59_run : box19941_9_gram58_left.bind (run row19941Orientation.signs 8 0xb7a1b74174ba71baa1b4b7a474b1b741) = box19941_9_gram59_run0 :=
  box19941_9_gram59_run0_eq

def box19941_9_gram59 : Tree 12 := .close 8 0xb7a1b74174ba71baa1b4b7a474b1b741
private theorem box19941_9_gram59_checked : box19941_9_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram58_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram59_run (by decide +kernel)

private def box19941_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram58_right.bind (run row19941Orientation.signs 9 0xba71b74174bab7a1b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_9_gram60_run0 : Option (Grid 12) := box19941_9_gram60_run0Rows.map Grid.ofRows
private theorem box19941_9_gram60_run0_eq : (box19941_9_gram58_right.bind (run row19941Orientation.signs 9 0xba71b74174bab7a1b74174ba71baa1b4b731)) = box19941_9_gram60_run0 := by decide +kernel

private theorem box19941_9_gram60_run : box19941_9_gram58_right.bind (run row19941Orientation.signs 9 0xba71b74174bab7a1b74174ba71baa1b4b731) = box19941_9_gram60_run0 :=
  box19941_9_gram60_run0_eq

def box19941_9_gram60 : Tree 12 := .close 9 0xba71b74174bab7a1b74174ba71baa1b4b731
private theorem box19941_9_gram60_checked : box19941_9_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram58_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram60_run (by decide +kernel)

def box19941_9_gram58 : Tree 12 := .split 1 0x74ba 1 11 (53542328021613) box19941_9_gram59 box19941_9_gram60
private theorem box19941_9_gram58_checked : box19941_9_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram58_run box19941_9_gram58_left_eq box19941_9_gram58_right_eq box19941_9_gram59_checked box19941_9_gram60_checked

def box19941_9_gram50 : Tree 12 := .split 6 0x8173708193b887b381b3b731 4 11 (41842886894570) box19941_9_gram51 box19941_9_gram58
private theorem box19941_9_gram50_checked : box19941_9_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram50_run box19941_9_gram50_left_eq box19941_9_gram50_right_eq box19941_9_gram51_checked box19941_9_gram58_checked

private def box19941_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram49_right.bind (run row19941Orientation.signs 2 0x708387b3))).map Grid.toRows)
private def box19941_9_gram61_run0 : Option (Grid 12) := box19941_9_gram61_run0Rows.map Grid.ofRows
private theorem box19941_9_gram61_run0_eq : (box19941_9_gram49_right.bind (run row19941Orientation.signs 2 0x708387b3)) = box19941_9_gram61_run0 := by decide +kernel

private theorem box19941_9_gram61_run : box19941_9_gram49_right.bind (run row19941Orientation.signs 2 0x708387b3) = box19941_9_gram61_run0 :=
  box19941_9_gram61_run0_eq

private def box19941_9_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram61_run0 0 0 4 11 (41842886894570) false).map Grid.toRows)
private def box19941_9_gram61_left : Option (Grid 12) := box19941_9_gram61_leftRows.map Grid.ofRows
private theorem box19941_9_gram61_left_eq : splitChild? row19941Orientation.signs box19941_9_gram61_run0 0 0 4 11 (41842886894570) false = box19941_9_gram61_left := by decide +kernel

private def box19941_9_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram61_run0 0 0 4 11 (41842886894570) true).map Grid.toRows)
private def box19941_9_gram61_right : Option (Grid 12) := box19941_9_gram61_rightRows.map Grid.ofRows
private theorem box19941_9_gram61_right_eq : splitChild? row19941Orientation.signs box19941_9_gram61_run0 0 0 4 11 (41842886894570) true = box19941_9_gram61_right := by decide +kernel

private theorem box19941_9_gram62_run : box19941_9_gram61_left.bind (run row19941Orientation.signs 0 0x0) = box19941_9_gram61_left :=
  run_from_zero row19941Orientation.signs 0 box19941_9_gram61_left

private def box19941_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram61_left 0 0 1 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram62_left : Option (Grid 12) := box19941_9_gram62_leftRows.map Grid.ofRows
private theorem box19941_9_gram62_left_eq : splitChild? row19941Orientation.signs box19941_9_gram61_left 0 0 1 11 (53542328021613) false = box19941_9_gram62_left := by decide +kernel

private def box19941_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram61_left 0 0 1 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram62_right : Option (Grid 12) := box19941_9_gram62_rightRows.map Grid.ofRows
private theorem box19941_9_gram62_right_eq : splitChild? row19941Orientation.signs box19941_9_gram61_left 0 0 1 11 (53542328021613) true = box19941_9_gram62_right := by decide +kernel

private def box19941_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram62_left.bind (run row19941Orientation.signs 5 0x4351b65254b1b251b051))).map Grid.toRows)
private def box19941_9_gram63_run0 : Option (Grid 12) := box19941_9_gram63_run0Rows.map Grid.ofRows
private theorem box19941_9_gram63_run0_eq : (box19941_9_gram62_left.bind (run row19941Orientation.signs 5 0x4351b65254b1b251b051)) = box19941_9_gram63_run0 := by decide +kernel

private theorem box19941_9_gram63_run : box19941_9_gram62_left.bind (run row19941Orientation.signs 5 0x4351b65254b1b251b051) = box19941_9_gram63_run0 :=
  box19941_9_gram63_run0_eq

private def box19941_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram63_run0 0 0 3 11 (-123738974783875) false).map Grid.toRows)
private def box19941_9_gram63_left : Option (Grid 12) := box19941_9_gram63_leftRows.map Grid.ofRows
private theorem box19941_9_gram63_left_eq : splitChild? row19941Orientation.signs box19941_9_gram63_run0 0 0 3 11 (-123738974783875) false = box19941_9_gram63_left := by decide +kernel

private def box19941_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram63_run0 0 0 3 11 (-123738974783875) true).map Grid.toRows)
private def box19941_9_gram63_right : Option (Grid 12) := box19941_9_gram63_rightRows.map Grid.ofRows
private theorem box19941_9_gram63_right_eq : splitChild? row19941Orientation.signs box19941_9_gram63_run0 0 0 3 11 (-123738974783875) true = box19941_9_gram63_right := by decide +kernel

private def box19941_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram63_left.bind (run row19941Orientation.signs 30 0x65406530632060b463949384b6526052653253b143b1b671635184b064b061b0b73053104310b21060b480b3605270b150b140b1b031b073b671b731))).map Grid.toRows)
private def box19941_9_gram64_run0 : Option (Grid 12) := box19941_9_gram64_run0Rows.map Grid.ofRows
private theorem box19941_9_gram64_run0_eq : (box19941_9_gram63_left.bind (run row19941Orientation.signs 30 0x65406530632060b463949384b6526052653253b143b1b671635184b064b061b0b73053104310b21060b480b3605270b150b140b1b031b073b671b731)) = box19941_9_gram64_run0 := by decide +kernel

private theorem box19941_9_gram64_run : box19941_9_gram63_left.bind (run row19941Orientation.signs 30 0x65406530632060b463949384b6526052653253b143b1b671635184b064b061b0b73053104310b21060b480b3605270b150b140b1b031b073b671b731) = box19941_9_gram64_run0 :=
  box19941_9_gram64_run0_eq

def box19941_9_gram64 : Tree 12 := .close 30 0x65406530632060b463949384b6526052653253b143b1b671635184b064b061b0b73053104310b21060b480b3605270b150b140b1b031b073b671b731
private theorem box19941_9_gram64_checked : box19941_9_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram64_run (by decide +kernel)

private def box19941_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram63_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_9_gram65_run0 : Option (Grid 12) := box19941_9_gram65_run0Rows.map Grid.ofRows
private theorem box19941_9_gram65_run0_eq : (box19941_9_gram63_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_9_gram65_run0 := by decide +kernel

private theorem box19941_9_gram65_run : box19941_9_gram63_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_9_gram65_run0 :=
  box19941_9_gram65_run0_eq

def box19941_9_gram65 : Tree 12 := .close 1 0xb031
private theorem box19941_9_gram65_checked : box19941_9_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram65_run (by decide +kernel)

def box19941_9_gram63 : Tree 12 := .split 5 0x4351b65254b1b251b051 3 11 (-123738974783875) box19941_9_gram64 box19941_9_gram65
private theorem box19941_9_gram63_checked : box19941_9_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram63_run box19941_9_gram63_left_eq box19941_9_gram63_right_eq box19941_9_gram64_checked box19941_9_gram65_checked

private def box19941_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram62_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_9_gram66_run0 : Option (Grid 12) := box19941_9_gram66_run0Rows.map Grid.ofRows
private theorem box19941_9_gram66_run0_eq : (box19941_9_gram62_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731)) = box19941_9_gram66_run0 := by decide +kernel

private theorem box19941_9_gram66_run : box19941_9_gram62_right.bind (run row19941Orientation.signs 9 0xb073705175baa5b4b65254b1b251b051b731) = box19941_9_gram66_run0 :=
  box19941_9_gram66_run0_eq

private def box19941_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram66_run0 0 0 3 11 (-123738974783875) false).map Grid.toRows)
private def box19941_9_gram66_left : Option (Grid 12) := box19941_9_gram66_leftRows.map Grid.ofRows
private theorem box19941_9_gram66_left_eq : splitChild? row19941Orientation.signs box19941_9_gram66_run0 0 0 3 11 (-123738974783875) false = box19941_9_gram66_left := by decide +kernel

private def box19941_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram66_run0 0 0 3 11 (-123738974783875) true).map Grid.toRows)
private def box19941_9_gram66_right : Option (Grid 12) := box19941_9_gram66_rightRows.map Grid.ofRows
private theorem box19941_9_gram66_right_eq : splitChild? row19941Orientation.signs box19941_9_gram66_run0 0 0 3 11 (-123738974783875) true = box19941_9_gram66_right := by decide +kernel

private def box19941_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram66_left.bind (run row19941Orientation.signs 32 0x9064906260526532923164b0b6806320869493849184908481b3605243b1904184b064b081b06520431060b4918480b350b140b1b671b03184b08173b07370b1708187b381b3b073b731))).map Grid.toRows)
private def box19941_9_gram67_run0 : Option (Grid 12) := box19941_9_gram67_run0Rows.map Grid.ofRows
private theorem box19941_9_gram67_run0_eq : (box19941_9_gram66_left.bind (run row19941Orientation.signs 32 0x9064906260526532923164b0b6806320869493849184908481b3605243b1904184b064b081b06520431060b4918480b350b140b1b671b03184b08173b07370b1708187b381b3b073b731)) = box19941_9_gram67_run0 := by decide +kernel

private def box19941_9_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram67_run0.bind (run row19941Orientation.signs 5 0x90649062605265329231))).map Grid.toRows)
private def box19941_9_gram67_run32 : Option (Grid 12) := box19941_9_gram67_run32Rows.map Grid.ofRows
private theorem box19941_9_gram67_run32_eq : (box19941_9_gram67_run0.bind (run row19941Orientation.signs 5 0x90649062605265329231)) = box19941_9_gram67_run32 := by decide +kernel

private theorem box19941_9_gram67_run : box19941_9_gram66_left.bind (run row19941Orientation.signs 37 0x9064906260526532923164b0b6806320869493849184908481b3605243b1904184b064b081b06520431060b4918480b350b140b1b671b03184b08173b07370b1708187b381b3b073b731) = box19941_9_gram67_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x9064906260526532923164b0b6806320869493849184908481b3605243b1904184b064b081b06520431060b4918480b350b140b1b671b03184b08173b07370b1708187b381b3b073b731 box19941_9_gram67_run0_eq (box19941_9_gram67_run32_eq)

def box19941_9_gram67 : Tree 12 := .close 37 0x9064906260526532923164b0b6806320869493849184908481b3605243b1904184b064b081b06520431060b4918480b350b140b1b671b03184b08173b07370b1708187b381b3b073b731
private theorem box19941_9_gram67_checked : box19941_9_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram67_run (by decide +kernel)

private def box19941_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram66_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031))).map Grid.toRows)
private def box19941_9_gram68_run0 : Option (Grid 12) := box19941_9_gram68_run0Rows.map Grid.ofRows
private theorem box19941_9_gram68_run0_eq : (box19941_9_gram66_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031)) = box19941_9_gram68_run0 := by decide +kernel

private theorem box19941_9_gram68_run : box19941_9_gram66_right.bind (run row19941Orientation.signs 4 0x105353b150b1b031) = box19941_9_gram68_run0 :=
  box19941_9_gram68_run0_eq

def box19941_9_gram68 : Tree 12 := .close 4 0x105353b150b1b031
private theorem box19941_9_gram68_checked : box19941_9_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram68_run (by decide +kernel)

def box19941_9_gram66 : Tree 12 := .split 9 0xb073705175baa5b4b65254b1b251b051b731 3 11 (-123738974783875) box19941_9_gram67 box19941_9_gram68
private theorem box19941_9_gram66_checked : box19941_9_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram66_run box19941_9_gram66_left_eq box19941_9_gram66_right_eq box19941_9_gram67_checked box19941_9_gram68_checked

def box19941_9_gram62 : Tree 12 := .split 0 0x0 1 11 (53542328021613) box19941_9_gram63 box19941_9_gram66
private theorem box19941_9_gram62_checked : box19941_9_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box19941_9_gram62_run box19941_9_gram62_left_eq box19941_9_gram62_right_eq box19941_9_gram63_checked box19941_9_gram66_checked

private def box19941_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram61_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_9_gram69_run0 : Option (Grid 12) := box19941_9_gram69_run0Rows.map Grid.ofRows
private theorem box19941_9_gram69_run0_eq : (box19941_9_gram61_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_9_gram69_run0 := by decide +kernel

private theorem box19941_9_gram69_run : box19941_9_gram61_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_9_gram69_run0 :=
  box19941_9_gram69_run0_eq

private def box19941_9_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram69_run0 0 0 1 11 (53542328021613) false).map Grid.toRows)
private def box19941_9_gram69_left : Option (Grid 12) := box19941_9_gram69_leftRows.map Grid.ofRows
private theorem box19941_9_gram69_left_eq : splitChild? row19941Orientation.signs box19941_9_gram69_run0 0 0 1 11 (53542328021613) false = box19941_9_gram69_left := by decide +kernel

private def box19941_9_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_9_gram69_run0 0 0 1 11 (53542328021613) true).map Grid.toRows)
private def box19941_9_gram69_right : Option (Grid 12) := box19941_9_gram69_rightRows.map Grid.ofRows
private theorem box19941_9_gram69_right_eq : splitChild? row19941Orientation.signs box19941_9_gram69_run0 0 0 1 11 (53542328021613) true = box19941_9_gram69_right := by decide +kernel

private def box19941_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram69_left.bind (run row19941Orientation.signs 26 0x86b0b680b640869480b3b65260526532b25184b064b021506320605250b140b1b031b073705175bab652a5b1b671b251b051b731))).map Grid.toRows)
private def box19941_9_gram70_run0 : Option (Grid 12) := box19941_9_gram70_run0Rows.map Grid.ofRows
private theorem box19941_9_gram70_run0_eq : (box19941_9_gram69_left.bind (run row19941Orientation.signs 26 0x86b0b680b640869480b3b65260526532b25184b064b021506320605250b140b1b031b073705175bab652a5b1b671b251b051b731)) = box19941_9_gram70_run0 := by decide +kernel

private theorem box19941_9_gram70_run : box19941_9_gram69_left.bind (run row19941Orientation.signs 26 0x86b0b680b640869480b3b65260526532b25184b064b021506320605250b140b1b031b073705175bab652a5b1b671b251b051b731) = box19941_9_gram70_run0 :=
  box19941_9_gram70_run0_eq

def box19941_9_gram70 : Tree 12 := .close 26 0x86b0b680b640869480b3b65260526532b25184b064b021506320605250b140b1b031b073705175bab652a5b1b671b251b051b731
private theorem box19941_9_gram70_checked : box19941_9_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram69_left = true :=
  Tree.checkToFrom_close_eq box19941_9_gram70_run (by decide +kernel)

private def box19941_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram69_right.bind (run row19941Orientation.signs 32 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b671b031b07370b1b07365326571705175ba71baa5b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_9_gram71_run0 : Option (Grid 12) := box19941_9_gram71_run0Rows.map Grid.ofRows
private theorem box19941_9_gram71_run0_eq : (box19941_9_gram69_right.bind (run row19941Orientation.signs 32 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b671b031b07370b1b07365326571705175ba71baa5b4b65254b1b251b051b731)) = box19941_9_gram71_run0 := by decide +kernel

private def box19941_9_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_9_gram71_run0.bind (run row19941Orientation.signs 6 0x6052653260b1b651635161b0))).map Grid.toRows)
private def box19941_9_gram71_run32 : Option (Grid 12) := box19941_9_gram71_run32Rows.map Grid.ofRows
private theorem box19941_9_gram71_run32_eq : (box19941_9_gram71_run0.bind (run row19941Orientation.signs 6 0x6052653260b1b651635161b0)) = box19941_9_gram71_run32 := by decide +kernel

private theorem box19941_9_gram71_run : box19941_9_gram69_right.bind (run row19941Orientation.signs 38 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b671b031b07370b1b07365326571705175ba71baa5b4b65254b1b251b051b731) = box19941_9_gram71_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b671b031b07370b1b07365326571705175ba71baa5b4b65254b1b251b051b731 box19941_9_gram71_run0_eq (box19941_9_gram71_run32_eq)

def box19941_9_gram71 : Tree 12 := .close 38 0x6052653260b1b651635161b0b680654061b460b4869460526532b67184b064b061b0b7306320605250b140b1b671b031b07370b1b07365326571705175ba71baa5b4b65254b1b251b051b731
private theorem box19941_9_gram71_checked : box19941_9_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram69_right = true :=
  Tree.checkToFrom_close_eq box19941_9_gram71_run (by decide +kernel)

def box19941_9_gram69 : Tree 12 := .split 1 0xa1b4 1 11 (53542328021613) box19941_9_gram70 box19941_9_gram71
private theorem box19941_9_gram69_checked : box19941_9_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram61_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram69_run box19941_9_gram69_left_eq box19941_9_gram69_right_eq box19941_9_gram70_checked box19941_9_gram71_checked

def box19941_9_gram61 : Tree 12 := .split 2 0x708387b3 4 11 (41842886894570) box19941_9_gram62 box19941_9_gram69
private theorem box19941_9_gram61_checked : box19941_9_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram61_run box19941_9_gram61_left_eq box19941_9_gram61_right_eq box19941_9_gram62_checked box19941_9_gram69_checked

def box19941_9_gram49 : Tree 12 := .split 0 0x0 3 11 (-135438415910918) box19941_9_gram50 box19941_9_gram61
theorem box19941_9_gram49_checked : box19941_9_gram49.checkToFrom row19941Orientation.signs (fun _ => false) box19941_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box19941_9_gram49_run box19941_9_gram49_left_eq box19941_9_gram49_right_eq box19941_9_gram50_checked box19941_9_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
