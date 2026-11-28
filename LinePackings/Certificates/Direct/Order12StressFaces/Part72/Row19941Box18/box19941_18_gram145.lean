module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_18_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram119_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_18_gram145_run0 : Option (Grid 12) := box19941_18_gram145_run0Rows.map Grid.ofRows
private theorem box19941_18_gram145_run0_eq : (box19941_18_gram119_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_18_gram145_run0 := by decide +kernel

private theorem box19941_18_gram145_run : box19941_18_gram119_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_18_gram145_run0 :=
  box19941_18_gram145_run0_eq

private def box19941_18_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram145_run0 0 0 3 11 (-148367213067232) false).map Grid.toRows)
private def box19941_18_gram145_left : Option (Grid 12) := box19941_18_gram145_leftRows.map Grid.ofRows
private theorem box19941_18_gram145_left_eq : splitChild? row19941Orientation.signs box19941_18_gram145_run0 0 0 3 11 (-148367213067232) false = box19941_18_gram145_left := by decide +kernel

private def box19941_18_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram145_run0 0 0 3 11 (-148367213067232) true).map Grid.toRows)
private def box19941_18_gram145_right : Option (Grid 12) := box19941_18_gram145_rightRows.map Grid.ofRows
private theorem box19941_18_gram145_right_eq : splitChild? row19941Orientation.signs box19941_18_gram145_run0 0 0 3 11 (-148367213067232) true = box19941_18_gram145_right := by decide +kernel

private def box19941_18_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram145_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram146_run0 : Option (Grid 12) := box19941_18_gram146_run0Rows.map Grid.ofRows
private theorem box19941_18_gram146_run0_eq : (box19941_18_gram145_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram146_run0 := by decide +kernel

private theorem box19941_18_gram146_run : box19941_18_gram145_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram146_run0 :=
  box19941_18_gram146_run0_eq

def box19941_18_gram146 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram146_checked : box19941_18_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram145_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram146_run (by decide +kernel)

private theorem box19941_18_gram147_run : box19941_18_gram145_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram145_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram145_right

private def box19941_18_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram145_right 0 0 1 11 (92309950884086) false).map Grid.toRows)
private def box19941_18_gram147_left : Option (Grid 12) := box19941_18_gram147_leftRows.map Grid.ofRows
private theorem box19941_18_gram147_left_eq : splitChild? row19941Orientation.signs box19941_18_gram145_right 0 0 1 11 (92309950884086) false = box19941_18_gram147_left := by decide +kernel

private def box19941_18_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram145_right 0 0 1 11 (92309950884086) true).map Grid.toRows)
private def box19941_18_gram147_right : Option (Grid 12) := box19941_18_gram147_rightRows.map Grid.ofRows
private theorem box19941_18_gram147_right_eq : splitChild? row19941Orientation.signs box19941_18_gram145_right 0 0 1 11 (92309950884086) true = box19941_18_gram147_right := by decide +kernel

private def box19941_18_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram147_left.bind (run row19941Orientation.signs 32 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b461b491a4a974a67474b164b1b671b471b741754174bab6a7a1b471b4a674b07364b154b1b671b471b74174bab471b74174ba70b4b073b74174ba70b4b051b741))).map Grid.toRows)
private def box19941_18_gram148_run0 : Option (Grid 12) := box19941_18_gram148_run0Rows.map Grid.ofRows
private theorem box19941_18_gram148_run0_eq : (box19941_18_gram147_left.bind (run row19941Orientation.signs 32 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b461b491a4a974a67474b164b1b671b471b741754174bab6a7a1b471b4a674b07364b154b1b671b471b74174bab471b74174ba70b4b073b74174ba70b4b051b741)) = box19941_18_gram148_run0 := by decide +kernel

private def box19941_18_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram148_run0.bind (run row19941Orientation.signs 32 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b4))).map Grid.toRows)
private def box19941_18_gram148_run32 : Option (Grid 12) := box19941_18_gram148_run32Rows.map Grid.ofRows
private theorem box19941_18_gram148_run32_eq : (box19941_18_gram148_run0.bind (run row19941Orientation.signs 32 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b4)) = box19941_18_gram148_run32 := by decide +kernel

private def box19941_18_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram148_run32.bind (run row19941Orientation.signs 22 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b1))).map Grid.toRows)
private def box19941_18_gram148_run64 : Option (Grid 12) := box19941_18_gram148_run64Rows.map Grid.ofRows
private theorem box19941_18_gram148_run64_eq : (box19941_18_gram148_run32.bind (run row19941Orientation.signs 22 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b1)) = box19941_18_gram148_run64 := by decide +kernel

private theorem box19941_18_gram148_run : box19941_18_gram147_left.bind (run row19941Orientation.signs 86 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b461b491a4a974a67474b164b1b671b471b741754174bab6a7a1b471b4a674b07364b154b1b671b471b74174bab471b74174ba70b4b073b74174ba70b4b051b741) = box19941_18_gram148_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b461b491a4a974a67474b164b1b671b471b741754174bab6a7a1b471b4a674b07364b154b1b671b471b74174bab471b74174ba70b4b073b74174ba70b4b051b741 box19941_18_gram148_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b4 box19941_18_gram148_run32_eq (box19941_18_gram148_run64_eq))

def box19941_18_gram148 : Tree 12 := .close 86 0x71927291926197407240723021309210321074ba4296219671b461b4b674917490747253906274b164b142b140b1b671b47192719761b741754190417031612074bab6a764a771b461b460b4b674a6749174725374b164b140b1b671b471b74174ba71bab6a7b26597b4a1b461b491a4a974a67474b164b1b671b471b741754174bab6a7a1b471b4a674b07364b154b1b671b471b74174bab471b74174ba70b4b073b74174ba70b4b051b741
private theorem box19941_18_gram148_checked : box19941_18_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram148_run (by decide +kernel)

private def box19941_18_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram147_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_18_gram149_run0 : Option (Grid 12) := box19941_18_gram149_run0Rows.map Grid.ofRows
private theorem box19941_18_gram149_run0_eq : (box19941_18_gram147_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_18_gram149_run0 := by decide +kernel

private theorem box19941_18_gram149_run : box19941_18_gram147_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_18_gram149_run0 :=
  box19941_18_gram149_run0_eq

def box19941_18_gram149 : Tree 12 := .close 1 0xb031
private theorem box19941_18_gram149_checked : box19941_18_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram149_run (by decide +kernel)

def box19941_18_gram147 : Tree 12 := .split 0 0x0 1 11 (92309950884086) box19941_18_gram148 box19941_18_gram149
private theorem box19941_18_gram147_checked : box19941_18_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram145_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram147_run box19941_18_gram147_left_eq box19941_18_gram147_right_eq box19941_18_gram148_checked box19941_18_gram149_checked

def box19941_18_gram145 : Tree 12 := .split 1 0x74ba 3 11 (-148367213067232) box19941_18_gram146 box19941_18_gram147
theorem box19941_18_gram145_checked : box19941_18_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram145_run box19941_18_gram145_left_eq box19941_18_gram145_right_eq box19941_18_gram146_checked box19941_18_gram147_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
