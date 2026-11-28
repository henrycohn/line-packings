module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box21.Bounds

/-! # Gram checks for row 19941 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_21_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram137_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_21_gram159_run0 : Option (Grid 12) := box19941_21_gram159_run0Rows.map Grid.ofRows
private theorem box19941_21_gram159_run0_eq : (box19941_21_gram137_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_21_gram159_run0 := by decide +kernel

private theorem box19941_21_gram159_run : box19941_21_gram137_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_21_gram159_run0 :=
  box19941_21_gram159_run0_eq

private def box19941_21_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram159_run0 0 0 3 11 (-148038571991382) false).map Grid.toRows)
private def box19941_21_gram159_left : Option (Grid 12) := box19941_21_gram159_leftRows.map Grid.ofRows
private theorem box19941_21_gram159_left_eq : splitChild? row19941Orientation.signs box19941_21_gram159_run0 0 0 3 11 (-148038571991382) false = box19941_21_gram159_left := by decide +kernel

private def box19941_21_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram159_run0 0 0 3 11 (-148038571991382) true).map Grid.toRows)
private def box19941_21_gram159_right : Option (Grid 12) := box19941_21_gram159_rightRows.map Grid.ofRows
private theorem box19941_21_gram159_right_eq : splitChild? row19941Orientation.signs box19941_21_gram159_run0 0 0 3 11 (-148038571991382) true = box19941_21_gram159_right := by decide +kernel

private def box19941_21_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram159_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram160_run0 : Option (Grid 12) := box19941_21_gram160_run0Rows.map Grid.ofRows
private theorem box19941_21_gram160_run0_eq : (box19941_21_gram159_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram160_run0 := by decide +kernel

private theorem box19941_21_gram160_run : box19941_21_gram159_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram160_run0 :=
  box19941_21_gram160_run0_eq

def box19941_21_gram160 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram160_checked : box19941_21_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram160_run (by decide +kernel)

private theorem box19941_21_gram161_run : box19941_21_gram159_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram159_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram159_right

private def box19941_21_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram159_right 0 0 1 11 (93538505663265) false).map Grid.toRows)
private def box19941_21_gram161_left : Option (Grid 12) := box19941_21_gram161_leftRows.map Grid.ofRows
private theorem box19941_21_gram161_left_eq : splitChild? row19941Orientation.signs box19941_21_gram159_right 0 0 1 11 (93538505663265) false = box19941_21_gram161_left := by decide +kernel

private def box19941_21_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram159_right 0 0 1 11 (93538505663265) true).map Grid.toRows)
private def box19941_21_gram161_right : Option (Grid 12) := box19941_21_gram161_rightRows.map Grid.ofRows
private theorem box19941_21_gram161_right_eq : splitChild? row19941Orientation.signs box19941_21_gram159_right 0 0 1 11 (93538505663265) true = box19941_21_gram161_right := by decide +kernel

private def box19941_21_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram161_left.bind (run row19941Orientation.signs 32 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471b74174bab671b471b74174bab073b471b74174ba71b470b4615365b240b1b671b471b74174bab073b74174ba70b4b073b74174bab74174ba70b4b251b051b741))).map Grid.toRows)
private def box19941_21_gram162_run0 : Option (Grid 12) := box19941_21_gram162_run0Rows.map Grid.ofRows
private theorem box19941_21_gram162_run0_eq : (box19941_21_gram161_left.bind (run row19941Orientation.signs 32 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471b74174bab671b471b74174bab073b471b74174ba71b470b4615365b240b1b671b471b74174bab073b74174ba70b4b073b74174bab74174ba70b4b251b051b741)) = box19941_21_gram162_run0 := by decide +kernel

private def box19941_21_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram162_run0.bind (run row19941Orientation.signs 32 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471))).map Grid.toRows)
private def box19941_21_gram162_run32 : Option (Grid 12) := box19941_21_gram162_run32Rows.map Grid.ofRows
private theorem box19941_21_gram162_run32_eq : (box19941_21_gram162_run0.bind (run row19941Orientation.signs 32 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471)) = box19941_21_gram162_run32 := by decide +kernel

private def box19941_21_gram162_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram162_run32.bind (run row19941Orientation.signs 8 0x74bab6a7a1b471b461b4a67461526532))).map Grid.toRows)
private def box19941_21_gram162_run64 : Option (Grid 12) := box19941_21_gram162_run64Rows.map Grid.ofRows
private theorem box19941_21_gram162_run64_eq : (box19941_21_gram162_run32.bind (run row19941Orientation.signs 8 0x74bab6a7a1b471b461b4a67461526532)) = box19941_21_gram162_run64 := by decide +kernel

private theorem box19941_21_gram162_run : box19941_21_gram161_left.bind (run row19941Orientation.signs 72 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471b74174bab671b471b74174bab073b471b74174ba71b470b4615365b240b1b671b471b74174bab073b74174ba70b4b073b74174bab74174ba70b4b251b051b741) = box19941_21_gram162_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471b74174bab671b471b74174bab073b471b74174ba71b470b4615365b240b1b671b471b74174bab073b74174ba70b4b073b74174bab74174ba70b4b251b051b741 box19941_21_gram162_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471 box19941_21_gram162_run32_eq (box19941_21_gram162_run64_eq))

private def box19941_21_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram162_run64 0 0 4 11 (89234948860083) false).map Grid.toRows)
private def box19941_21_gram162_left : Option (Grid 12) := box19941_21_gram162_leftRows.map Grid.ofRows
private theorem box19941_21_gram162_left_eq : splitChild? row19941Orientation.signs box19941_21_gram162_run64 0 0 4 11 (89234948860083) false = box19941_21_gram162_left := by decide +kernel

private def box19941_21_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram162_run64 0 0 4 11 (89234948860083) true).map Grid.toRows)
private def box19941_21_gram162_right : Option (Grid 12) := box19941_21_gram162_rightRows.map Grid.ofRows
private theorem box19941_21_gram162_right_eq : splitChild? row19941Orientation.signs box19941_21_gram162_run64 0 0 4 11 (89234948860083) true = box19941_21_gram162_right := by decide +kernel

private def box19941_21_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram162_left.bind (run row19941Orientation.signs 32 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b741904163707230612074bab6a764a7b26561b460b4b974b674917464b1b671b7417031612074ba71bab6a797b4a1b461b460b491a4a974b674a67464b140b1b671b741))).map Grid.toRows)
private def box19941_21_gram163_run0 : Option (Grid 12) := box19941_21_gram163_run0Rows.map Grid.ofRows
private theorem box19941_21_gram163_run0_eq : (box19941_21_gram162_left.bind (run row19941Orientation.signs 32 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b741904163707230612074bab6a764a7b26561b460b4b974b674917464b1b671b7417031612074ba71bab6a797b4a1b461b460b491a4a974b674a67464b140b1b671b741)) = box19941_21_gram163_run0 := by decide +kernel

private def box19941_21_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram163_run0.bind (run row19941Orientation.signs 32 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b7419041))).map Grid.toRows)
private def box19941_21_gram163_run32 : Option (Grid 12) := box19941_21_gram163_run32Rows.map Grid.ofRows
private theorem box19941_21_gram163_run32_eq : (box19941_21_gram163_run0.bind (run row19941Orientation.signs 32 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b7419041)) = box19941_21_gram163_run32 := by decide +kernel

private def box19941_21_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram163_run32.bind (run row19941Orientation.signs 3 0x217661b42173))).map Grid.toRows)
private def box19941_21_gram163_run64 : Option (Grid 12) := box19941_21_gram163_run64Rows.map Grid.ofRows
private theorem box19941_21_gram163_run64_eq : (box19941_21_gram163_run32.bind (run row19941Orientation.signs 3 0x217661b42173)) = box19941_21_gram163_run64 := by decide +kernel

private theorem box19941_21_gram163_run : box19941_21_gram162_left.bind (run row19941Orientation.signs 67 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b741904163707230612074bab6a764a7b26561b460b4b974b674917464b1b671b7417031612074ba71bab6a797b4a1b461b460b491a4a974b674a67464b140b1b671b741) = box19941_21_gram163_run64 :=
  run_from_eq row19941Orientation.signs 32 35 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b741904163707230612074bab6a764a7b26561b460b4b974b674917464b1b671b7417031612074ba71bab6a797b4a1b461b460b491a4a974b674a67464b140b1b671b741 box19941_21_gram163_run0_eq (run_from_eq row19941Orientation.signs 32 3 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b7419041 box19941_21_gram163_run32_eq (box19941_21_gram163_run64_eq))

def box19941_21_gram163 : Tree 12 := .close 67 0x217661b42173719264b1b691729192619740724021306120321074bab6a7649772964296219661b460b4b974b6749174907490626152653264b192b142b1b6719761b741904163707230612074bab6a764a7b26561b460b4b974b674917464b1b671b7417031612074ba71bab6a797b4a1b461b460b491a4a974b674a67464b140b1b671b741
private theorem box19941_21_gram163_checked : box19941_21_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram163_run (by decide +kernel)

private def box19941_21_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram162_right.bind (run row19941Orientation.signs 5 0xb1a7a1b471b4b7a474b1))).map Grid.toRows)
private def box19941_21_gram164_run0 : Option (Grid 12) := box19941_21_gram164_run0Rows.map Grid.ofRows
private theorem box19941_21_gram164_run0_eq : (box19941_21_gram162_right.bind (run row19941Orientation.signs 5 0xb1a7a1b471b4b7a474b1)) = box19941_21_gram164_run0 := by decide +kernel

private theorem box19941_21_gram164_run : box19941_21_gram162_right.bind (run row19941Orientation.signs 5 0xb1a7a1b471b4b7a474b1) = box19941_21_gram164_run0 :=
  box19941_21_gram164_run0_eq

def box19941_21_gram164 : Tree 12 := .close 5 0xb1a7a1b471b4b7a474b1
private theorem box19941_21_gram164_checked : box19941_21_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram164_run (by decide +kernel)

def box19941_21_gram162 : Tree 12 := .split 72 0x74bab6a7a1b471b461b4a6746152653264b1b471b74174ba63b8b6a771b461b4a6746152653264b1b671b471b74174ba63b8b6a771b4a6746152653264b1b671b471b74174ba63b8b6a771b4a674b471b74174bab671b471b74174bab073b471b74174ba71b470b4615365b240b1b671b471b74174bab073b74174ba70b4b073b74174bab74174ba70b4b251b051b741 4 11 (89234948860083) box19941_21_gram163 box19941_21_gram164
private theorem box19941_21_gram162_checked : box19941_21_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram161_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram162_run box19941_21_gram162_left_eq box19941_21_gram162_right_eq box19941_21_gram163_checked box19941_21_gram164_checked

private def box19941_21_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram161_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_21_gram165_run0 : Option (Grid 12) := box19941_21_gram165_run0Rows.map Grid.ofRows
private theorem box19941_21_gram165_run0_eq : (box19941_21_gram161_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_21_gram165_run0 := by decide +kernel

private theorem box19941_21_gram165_run : box19941_21_gram161_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_21_gram165_run0 :=
  box19941_21_gram165_run0_eq

def box19941_21_gram165 : Tree 12 := .close 1 0xb031
private theorem box19941_21_gram165_checked : box19941_21_gram165.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram161_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram165_run (by decide +kernel)

def box19941_21_gram161 : Tree 12 := .split 0 0x0 1 11 (93538505663265) box19941_21_gram162 box19941_21_gram165
private theorem box19941_21_gram161_checked : box19941_21_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram159_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram161_run box19941_21_gram161_left_eq box19941_21_gram161_right_eq box19941_21_gram162_checked box19941_21_gram165_checked

def box19941_21_gram159 : Tree 12 := .split 1 0x74ba 3 11 (-148038571991382) box19941_21_gram160 box19941_21_gram161
theorem box19941_21_gram159_checked : box19941_21_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram137_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram159_run box19941_21_gram159_left_eq box19941_21_gram159_right_eq box19941_21_gram160_checked box19941_21_gram161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
