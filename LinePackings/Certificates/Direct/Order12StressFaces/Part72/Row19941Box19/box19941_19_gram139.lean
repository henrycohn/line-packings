module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box19.Bounds

/-! # Gram checks for row 19941 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_19_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram113_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_19_gram139_run0 : Option (Grid 12) := box19941_19_gram139_run0Rows.map Grid.ofRows
private theorem box19941_19_gram139_run0_eq : (box19941_19_gram113_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_19_gram139_run0 := by decide +kernel

private theorem box19941_19_gram139_run : box19941_19_gram113_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_19_gram139_run0 :=
  box19941_19_gram139_run0_eq

private def box19941_19_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram139_run0 0 0 3 11 (-148258736112211) false).map Grid.toRows)
private def box19941_19_gram139_left : Option (Grid 12) := box19941_19_gram139_leftRows.map Grid.ofRows
private theorem box19941_19_gram139_left_eq : splitChild? row19941Orientation.signs box19941_19_gram139_run0 0 0 3 11 (-148258736112211) false = box19941_19_gram139_left := by decide +kernel

private def box19941_19_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram139_run0 0 0 3 11 (-148258736112211) true).map Grid.toRows)
private def box19941_19_gram139_right : Option (Grid 12) := box19941_19_gram139_rightRows.map Grid.ofRows
private theorem box19941_19_gram139_right_eq : splitChild? row19941Orientation.signs box19941_19_gram139_run0 0 0 3 11 (-148258736112211) true = box19941_19_gram139_right := by decide +kernel

private def box19941_19_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram139_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram140_run0 : Option (Grid 12) := box19941_19_gram140_run0Rows.map Grid.ofRows
private theorem box19941_19_gram140_run0_eq : (box19941_19_gram139_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram140_run0 := by decide +kernel

private theorem box19941_19_gram140_run : box19941_19_gram139_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram140_run0 :=
  box19941_19_gram140_run0_eq

def box19941_19_gram140 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram140_checked : box19941_19_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram139_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram140_run (by decide +kernel)

private theorem box19941_19_gram141_run : box19941_19_gram139_right.bind (run row19941Orientation.signs 0 0x0) = box19941_19_gram139_right :=
  run_from_zero row19941Orientation.signs 0 box19941_19_gram139_right

private def box19941_19_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram139_right 0 0 1 11 (92719166090920) false).map Grid.toRows)
private def box19941_19_gram141_left : Option (Grid 12) := box19941_19_gram141_leftRows.map Grid.ofRows
private theorem box19941_19_gram141_left_eq : splitChild? row19941Orientation.signs box19941_19_gram139_right 0 0 1 11 (92719166090920) false = box19941_19_gram141_left := by decide +kernel

private def box19941_19_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_19_gram139_right 0 0 1 11 (92719166090920) true).map Grid.toRows)
private def box19941_19_gram141_right : Option (Grid 12) := box19941_19_gram141_rightRows.map Grid.ofRows
private theorem box19941_19_gram141_right_eq : splitChild? row19941Orientation.signs box19941_19_gram139_right 0 0 1 11 (92719166090920) true = box19941_19_gram141_right := by decide +kernel

private def box19941_19_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram141_left.bind (run row19941Orientation.signs 32 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b74174ba63b8b6a7a1b471b461b4a674b07364b1b671b471b74174bab6a771b470b4a974a674b07365b2b671b471b74174bab74174ba70b4b74174bab251b051b741))).map Grid.toRows)
private def box19941_19_gram142_run0 : Option (Grid 12) := box19941_19_gram142_run0Rows.map Grid.ofRows
private theorem box19941_19_gram142_run0_eq : (box19941_19_gram141_left.bind (run row19941Orientation.signs 32 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b74174ba63b8b6a7a1b471b461b4a674b07364b1b671b471b74174bab6a771b470b4a974a674b07365b2b671b471b74174bab74174ba70b4b74174bab251b051b741)) = box19941_19_gram142_run0 := by decide +kernel

private def box19941_19_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram142_run0.bind (run row19941Orientation.signs 32 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b741))).map Grid.toRows)
private def box19941_19_gram142_run32 : Option (Grid 12) := box19941_19_gram142_run32Rows.map Grid.ofRows
private theorem box19941_19_gram142_run32_eq : (box19941_19_gram142_run0.bind (run row19941Orientation.signs 32 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b741)) = box19941_19_gram142_run32 := by decide +kernel

private def box19941_19_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram142_run32.bind (run row19941Orientation.signs 32 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761))).map Grid.toRows)
private def box19941_19_gram142_run64 : Option (Grid 12) := box19941_19_gram142_run64Rows.map Grid.ofRows
private theorem box19941_19_gram142_run64_eq : (box19941_19_gram142_run32.bind (run row19941Orientation.signs 32 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761)) = box19941_19_gram142_run64 := by decide +kernel

private def box19941_19_gram142_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram142_run64.bind (run row19941Orientation.signs 16 0x217421737192729192619740724021306120321074ba72964296219671b461b4))).map Grid.toRows)
private def box19941_19_gram142_run96 : Option (Grid 12) := box19941_19_gram142_run96Rows.map Grid.ofRows
private theorem box19941_19_gram142_run96_eq : (box19941_19_gram142_run64.bind (run row19941Orientation.signs 16 0x217421737192729192619740724021306120321074ba72964296219671b461b4)) = box19941_19_gram142_run96 := by decide +kernel

private theorem box19941_19_gram142_run : box19941_19_gram141_left.bind (run row19941Orientation.signs 112 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b74174ba63b8b6a7a1b471b461b4a674b07364b1b671b471b74174bab6a771b470b4a974a674b07365b2b671b471b74174bab74174ba70b4b74174bab251b051b741) = box19941_19_gram142_run96 :=
  run_from_eq row19941Orientation.signs 32 80 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b74174ba63b8b6a7a1b471b461b4a674b07364b1b671b471b74174bab6a771b470b4a974a674b07365b2b671b471b74174bab74174ba70b4b74174bab251b051b741 box19941_19_gram142_run0_eq (run_from_eq row19941Orientation.signs 32 48 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b741 box19941_19_gram142_run32_eq (run_from_eq row19941Orientation.signs 32 16 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761 box19941_19_gram142_run64_eq (box19941_19_gram142_run96_eq)))

def box19941_19_gram142 : Tree 12 := .close 112 0x217421737192729192619740724021306120321074ba72964296219671b461b470946094b6749174906264b192b142b140b1b691b4719761b741612074bab6a764a771b461b46094b974b67491749074906264b192b190b140b1b671b4719761b7419041612074bab6a764a7b26561b460b4b974b674917464b140b1b671b471b74174bab6a797b471b461b491a4b674a67461526052653264b150b1b471b74174ba63b8b6a7a1b471b461b4a674b07364b1b671b471b74174bab6a771b470b4a974a674b07365b2b671b471b74174bab74174ba70b4b74174bab251b051b741
private theorem box19941_19_gram142_checked : box19941_19_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram141_left = true :=
  Tree.checkToFrom_close_eq box19941_19_gram142_run (by decide +kernel)

private def box19941_19_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_19_gram141_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_19_gram143_run0 : Option (Grid 12) := box19941_19_gram143_run0Rows.map Grid.ofRows
private theorem box19941_19_gram143_run0_eq : (box19941_19_gram141_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_19_gram143_run0 := by decide +kernel

private theorem box19941_19_gram143_run : box19941_19_gram141_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_19_gram143_run0 :=
  box19941_19_gram143_run0_eq

def box19941_19_gram143 : Tree 12 := .close 1 0xb031
private theorem box19941_19_gram143_checked : box19941_19_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram141_right = true :=
  Tree.checkToFrom_close_eq box19941_19_gram143_run (by decide +kernel)

def box19941_19_gram141 : Tree 12 := .split 0 0x0 1 11 (92719166090920) box19941_19_gram142 box19941_19_gram143
private theorem box19941_19_gram141_checked : box19941_19_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram139_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram141_run box19941_19_gram141_left_eq box19941_19_gram141_right_eq box19941_19_gram142_checked box19941_19_gram143_checked

def box19941_19_gram139 : Tree 12 := .split 1 0x74ba 3 11 (-148258736112211) box19941_19_gram140 box19941_19_gram141
theorem box19941_19_gram139_checked : box19941_19_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_19_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_19_gram139_run box19941_19_gram139_left_eq box19941_19_gram139_right_eq box19941_19_gram140_checked box19941_19_gram141_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
