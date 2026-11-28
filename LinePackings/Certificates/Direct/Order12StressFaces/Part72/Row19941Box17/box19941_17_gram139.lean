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
private def box19941_17_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram113_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_17_gram139_run0 : Option (Grid 12) := box19941_17_gram139_run0Rows.map Grid.ofRows
private theorem box19941_17_gram139_run0_eq : (box19941_17_gram113_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_17_gram139_run0 := by decide +kernel

private theorem box19941_17_gram139_run : box19941_17_gram113_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_17_gram139_run0 :=
  box19941_17_gram139_run0_eq

private def box19941_17_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram139_run0 0 0 3 11 (-148474622523558) false).map Grid.toRows)
private def box19941_17_gram139_left : Option (Grid 12) := box19941_17_gram139_leftRows.map Grid.ofRows
private theorem box19941_17_gram139_left_eq : splitChild? row19941Orientation.signs box19941_17_gram139_run0 0 0 3 11 (-148474622523558) false = box19941_17_gram139_left := by decide +kernel

private def box19941_17_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram139_run0 0 0 3 11 (-148474622523558) true).map Grid.toRows)
private def box19941_17_gram139_right : Option (Grid 12) := box19941_17_gram139_rightRows.map Grid.ofRows
private theorem box19941_17_gram139_right_eq : splitChild? row19941Orientation.signs box19941_17_gram139_run0 0 0 3 11 (-148474622523558) true = box19941_17_gram139_right := by decide +kernel

private def box19941_17_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram139_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram140_run0 : Option (Grid 12) := box19941_17_gram140_run0Rows.map Grid.ofRows
private theorem box19941_17_gram140_run0_eq : (box19941_17_gram139_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram140_run0 := by decide +kernel

private theorem box19941_17_gram140_run : box19941_17_gram139_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram140_run0 :=
  box19941_17_gram140_run0_eq

def box19941_17_gram140 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram140_checked : box19941_17_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram140_run (by decide +kernel)

private theorem box19941_17_gram141_run : box19941_17_gram139_right.bind (run row19941Orientation.signs 0 0x0) = box19941_17_gram139_right :=
  run_from_zero row19941Orientation.signs 0 box19941_17_gram139_right

private def box19941_17_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram139_right 0 0 1 11 (91901038730146) false).map Grid.toRows)
private def box19941_17_gram141_left : Option (Grid 12) := box19941_17_gram141_leftRows.map Grid.ofRows
private theorem box19941_17_gram141_left_eq : splitChild? row19941Orientation.signs box19941_17_gram139_right 0 0 1 11 (91901038730146) false = box19941_17_gram141_left := by decide +kernel

private def box19941_17_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram139_right 0 0 1 11 (91901038730146) true).map Grid.toRows)
private def box19941_17_gram141_right : Option (Grid 12) := box19941_17_gram141_rightRows.map Grid.ofRows
private theorem box19941_17_gram141_right_eq : splitChild? row19941Orientation.signs box19941_17_gram139_right 0 0 1 11 (91901038730146) true = box19941_17_gram141_right := by decide +kernel

private def box19941_17_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram141_left.bind (run row19941Orientation.signs 32 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671b471b7417541612074ba71bab6a797b4a1b491a4a974a674b07364b154b1b671b471b74174baa1b471b470b4b471b74174bab74174bab65274b1b251b051b741))).map Grid.toRows)
private def box19941_17_gram142_run0 : Option (Grid 12) := box19941_17_gram142_run0Rows.map Grid.ofRows
private theorem box19941_17_gram142_run0_eq : (box19941_17_gram141_left.bind (run row19941Orientation.signs 32 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671b471b7417541612074ba71bab6a797b4a1b491a4a974a674b07364b154b1b671b471b74174baa1b471b470b4b471b74174bab74174bab65274b1b251b051b741)) = box19941_17_gram142_run0 := by decide +kernel

private def box19941_17_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram142_run0.bind (run row19941Orientation.signs 32 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671))).map Grid.toRows)
private def box19941_17_gram142_run32 : Option (Grid 12) := box19941_17_gram142_run32Rows.map Grid.ofRows
private theorem box19941_17_gram142_run32_eq : (box19941_17_gram142_run0.bind (run row19941Orientation.signs 32 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671)) = box19941_17_gram142_run32 := by decide +kernel

private def box19941_17_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram142_run32.bind (run row19941Orientation.signs 8 0x972197407240723021307210321074ba))).map Grid.toRows)
private def box19941_17_gram142_run64 : Option (Grid 12) := box19941_17_gram142_run64Rows.map Grid.ofRows
private theorem box19941_17_gram142_run64_eq : (box19941_17_gram142_run32.bind (run row19941Orientation.signs 8 0x972197407240723021307210321074ba)) = box19941_17_gram142_run64 := by decide +kernel

private theorem box19941_17_gram142_run : box19941_17_gram141_left.bind (run row19941Orientation.signs 72 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671b471b7417541612074ba71bab6a797b4a1b491a4a974a674b07364b154b1b671b471b74174baa1b471b470b4b471b74174bab74174bab65274b1b251b051b741) = box19941_17_gram142_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671b471b7417541612074ba71bab6a797b4a1b491a4a974a674b07364b154b1b671b471b74174baa1b471b470b4b471b74174bab74174bab65274b1b251b051b741 box19941_17_gram142_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671 box19941_17_gram142_run32_eq (box19941_17_gram142_run64_eq))

def box19941_17_gram142 : Tree 12 := .close 72 0x972197407240723021307210321074ba4296219671b461b4b67491749074906274b164b140b1b671b47192719761b74190417031612074bab6a764a771b461b460b4a6749174725374b164b140b1b671b471b7417541612074ba71bab6a797b4a1b491a4a974a674b07364b154b1b671b471b74174baa1b471b470b4b471b74174bab74174bab65274b1b251b051b741
private theorem box19941_17_gram142_checked : box19941_17_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram142_run (by decide +kernel)

private def box19941_17_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram141_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram143_run0 : Option (Grid 12) := box19941_17_gram143_run0Rows.map Grid.ofRows
private theorem box19941_17_gram143_run0_eq : (box19941_17_gram141_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram143_run0 := by decide +kernel

private theorem box19941_17_gram143_run : box19941_17_gram141_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram143_run0 :=
  box19941_17_gram143_run0_eq

def box19941_17_gram143 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram143_checked : box19941_17_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram143_run (by decide +kernel)

def box19941_17_gram141 : Tree 12 := .split 0 0x0 1 11 (91901038730146) box19941_17_gram142 box19941_17_gram143
private theorem box19941_17_gram141_checked : box19941_17_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram141_run box19941_17_gram141_left_eq box19941_17_gram141_right_eq box19941_17_gram142_checked box19941_17_gram143_checked

def box19941_17_gram139 : Tree 12 := .split 1 0x74ba 3 11 (-148474622523558) box19941_17_gram140 box19941_17_gram141
theorem box19941_17_gram139_checked : box19941_17_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram139_run box19941_17_gram139_left_eq box19941_17_gram139_right_eq box19941_17_gram140_checked box19941_17_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
