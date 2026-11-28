module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_22_gram171_run : box19941_22_gram147_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram147_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram147_right

private def box19941_22_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram147_right 0 0 3 11 (-147926880977798) false).map Grid.toRows)
private def box19941_22_gram171_left : Option (Grid 12) := box19941_22_gram171_leftRows.map Grid.ofRows
private theorem box19941_22_gram171_left_eq : splitChild? row19941Orientation.signs box19941_22_gram147_right 0 0 3 11 (-147926880977798) false = box19941_22_gram171_left := by decide +kernel

private def box19941_22_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram147_right 0 0 3 11 (-147926880977798) true).map Grid.toRows)
private def box19941_22_gram171_right : Option (Grid 12) := box19941_22_gram171_rightRows.map Grid.ofRows
private theorem box19941_22_gram171_right_eq : splitChild? row19941Orientation.signs box19941_22_gram147_right 0 0 3 11 (-147926880977798) true = box19941_22_gram171_right := by decide +kernel

private def box19941_22_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram171_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram172_run0 : Option (Grid 12) := box19941_22_gram172_run0Rows.map Grid.ofRows
private theorem box19941_22_gram172_run0_eq : (box19941_22_gram171_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram172_run0 := by decide +kernel

private theorem box19941_22_gram172_run : box19941_22_gram171_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram172_run0 :=
  box19941_22_gram172_run0_eq

def box19941_22_gram172 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram172_checked : box19941_22_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram171_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram172_run (by decide +kernel)

private def box19941_22_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram171_right.bind (run row19941Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box19941_22_gram173_run0 : Option (Grid 12) := box19941_22_gram173_run0Rows.map Grid.ofRows
private theorem box19941_22_gram173_run0_eq : (box19941_22_gram171_right.bind (run row19941Orientation.signs 1 0x81b3)) = box19941_22_gram173_run0 := by decide +kernel

private theorem box19941_22_gram173_run : box19941_22_gram171_right.bind (run row19941Orientation.signs 1 0x81b3) = box19941_22_gram173_run0 :=
  box19941_22_gram173_run0_eq

private def box19941_22_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram173_run0 0 0 1 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram173_left : Option (Grid 12) := box19941_22_gram173_leftRows.map Grid.ofRows
private theorem box19941_22_gram173_left_eq : splitChild? row19941Orientation.signs box19941_22_gram173_run0 0 0 1 11 (93948630028776) false = box19941_22_gram173_left := by decide +kernel

private def box19941_22_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram173_run0 0 0 1 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram173_right : Option (Grid 12) := box19941_22_gram173_rightRows.map Grid.ofRows
private theorem box19941_22_gram173_right_eq : splitChild? row19941Orientation.signs box19941_22_gram173_run0 0 0 1 11 (93948630028776) true = box19941_22_gram173_right := by decide +kernel

private def box19941_22_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram173_left.bind (run row19941Orientation.signs 32 0x74bab07370b4b07340b1b471b74174bab6a770b4b471b74174bab073b471b74174ba70b4a674b073b471b74174bab74174ba70b4b073b74174ba70b4b073b74174ba70b4b74174bab251b051b731))).map Grid.toRows)
private def box19941_22_gram174_run0 : Option (Grid 12) := box19941_22_gram174_run0Rows.map Grid.ofRows
private theorem box19941_22_gram174_run0_eq : (box19941_22_gram173_left.bind (run row19941Orientation.signs 32 0x74bab07370b4b07340b1b471b74174bab6a770b4b471b74174bab073b471b74174ba70b4a674b073b471b74174bab74174ba70b4b073b74174ba70b4b073b74174ba70b4b74174bab251b051b731)) = box19941_22_gram174_run0 := by decide +kernel

private def box19941_22_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram174_run0.bind (run row19941Orientation.signs 7 0x74bab07370b4b07340b1b471b741))).map Grid.toRows)
private def box19941_22_gram174_run32 : Option (Grid 12) := box19941_22_gram174_run32Rows.map Grid.ofRows
private theorem box19941_22_gram174_run32_eq : (box19941_22_gram174_run0.bind (run row19941Orientation.signs 7 0x74bab07370b4b07340b1b471b741)) = box19941_22_gram174_run32 := by decide +kernel

private theorem box19941_22_gram174_run : box19941_22_gram173_left.bind (run row19941Orientation.signs 39 0x74bab07370b4b07340b1b471b74174bab6a770b4b471b74174bab073b471b74174ba70b4a674b073b471b74174bab74174ba70b4b073b74174ba70b4b073b74174ba70b4b74174bab251b051b731) = box19941_22_gram174_run32 :=
  run_from_eq row19941Orientation.signs 32 7 0x74bab07370b4b07340b1b471b74174bab6a770b4b471b74174bab073b471b74174ba70b4a674b073b471b74174bab74174ba70b4b073b74174ba70b4b073b74174ba70b4b74174bab251b051b731 box19941_22_gram174_run0_eq (box19941_22_gram174_run32_eq)

private def box19941_22_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram174_run32 0 0 4 11 (92365234970632) false).map Grid.toRows)
private def box19941_22_gram174_left : Option (Grid 12) := box19941_22_gram174_leftRows.map Grid.ofRows
private theorem box19941_22_gram174_left_eq : splitChild? row19941Orientation.signs box19941_22_gram174_run32 0 0 4 11 (92365234970632) false = box19941_22_gram174_left := by decide +kernel

private def box19941_22_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram174_run32 0 0 4 11 (92365234970632) true).map Grid.toRows)
private def box19941_22_gram174_right : Option (Grid 12) := box19941_22_gram174_rightRows.map Grid.ofRows
private theorem box19941_22_gram174_right_eq : splitChild? row19941Orientation.signs box19941_22_gram174_run32 0 0 4 11 (92365234970632) true = box19941_22_gram174_right := by decide +kernel

private def box19941_22_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram174_left.bind (run row19941Orientation.signs 32 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b460b4b974b674a674917464b1b671b741612074ba63b8b6a797b461b460b491a4a974a67464b1b671b741703174ba71bab6a7a1b461b4a67464b140b1b671b741))).map Grid.toRows)
private def box19941_22_gram175_run0 : Option (Grid 12) := box19941_22_gram175_run0Rows.map Grid.ofRows
private theorem box19941_22_gram175_run0_eq : (box19941_22_gram174_left.bind (run row19941Orientation.signs 32 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b460b4b974b674a674917464b1b671b741612074ba63b8b6a797b461b460b491a4a974a67464b1b671b741703174ba71bab6a7a1b461b4a67464b140b1b671b741)) = box19941_22_gram175_run0 := by decide +kernel

private def box19941_22_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram175_run0.bind (run row19941Orientation.signs 32 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b4))).map Grid.toRows)
private def box19941_22_gram175_run32 : Option (Grid 12) := box19941_22_gram175_run32Rows.map Grid.ofRows
private theorem box19941_22_gram175_run32_eq : (box19941_22_gram175_run0.bind (run row19941Orientation.signs 32 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b4)) = box19941_22_gram175_run32 := by decide +kernel

private def box19941_22_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram175_run32.bind (run row19941Orientation.signs 22 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b6749174))).map Grid.toRows)
private def box19941_22_gram175_run64 : Option (Grid 12) := box19941_22_gram175_run64Rows.map Grid.ofRows
private theorem box19941_22_gram175_run64_eq : (box19941_22_gram175_run32.bind (run row19941Orientation.signs 22 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b6749174)) = box19941_22_gram175_run64 := by decide +kernel

private theorem box19941_22_gram175_run : box19941_22_gram174_left.bind (run row19941Orientation.signs 86 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b460b4b974b674a674917464b1b671b741612074ba63b8b6a797b461b460b491a4a974a67464b1b671b741703174ba71bab6a7a1b461b4a67464b140b1b671b741) = box19941_22_gram175_run64 :=
  run_from_eq row19941Orientation.signs 32 54 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b460b4b974b674a674917464b1b671b741612074ba63b8b6a797b461b460b491a4a974a67464b1b671b741703174ba71bab6a7a1b461b4a67464b140b1b671b741 box19941_22_gram175_run0_eq (run_from_eq row19941Orientation.signs 32 22 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b4 box19941_22_gram175_run32_eq (box19941_22_gram175_run64_eq))

def box19941_22_gram175 : Tree 12 := .close 86 0x31909130931093b89174907490626052b96192615021974021306120321074bab6a7219661b46094b67491749074906264b192b1b691b7419740612074bab6a764a7b26561b460b4b974b674917490749062653264b192b190819761b7419041612074bab6a764a7b26561b460b4b974b674a674917464b1b671b741612074ba63b8b6a797b461b460b491a4a974a67464b1b671b741703174ba71bab6a7a1b461b4a67464b140b1b671b741
private theorem box19941_22_gram175_checked : box19941_22_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram174_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram175_run (by decide +kernel)

private def box19941_22_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram174_right.bind (run row19941Orientation.signs 7 0x71baa1b7b1a7a1b471b4b7a474b1))).map Grid.toRows)
private def box19941_22_gram176_run0 : Option (Grid 12) := box19941_22_gram176_run0Rows.map Grid.ofRows
private theorem box19941_22_gram176_run0_eq : (box19941_22_gram174_right.bind (run row19941Orientation.signs 7 0x71baa1b7b1a7a1b471b4b7a474b1)) = box19941_22_gram176_run0 := by decide +kernel

private theorem box19941_22_gram176_run : box19941_22_gram174_right.bind (run row19941Orientation.signs 7 0x71baa1b7b1a7a1b471b4b7a474b1) = box19941_22_gram176_run0 :=
  box19941_22_gram176_run0_eq

def box19941_22_gram176 : Tree 12 := .close 7 0x71baa1b7b1a7a1b471b4b7a474b1
private theorem box19941_22_gram176_checked : box19941_22_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram174_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram176_run (by decide +kernel)

def box19941_22_gram174 : Tree 12 := .split 39 0x74bab07370b4b07340b1b471b74174bab6a770b4b471b74174bab073b471b74174ba70b4a674b073b471b74174bab74174ba70b4b073b74174ba70b4b073b74174ba70b4b74174bab251b051b731 4 11 (92365234970632) box19941_22_gram175 box19941_22_gram176
private theorem box19941_22_gram174_checked : box19941_22_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram173_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram174_run box19941_22_gram174_left_eq box19941_22_gram174_right_eq box19941_22_gram175_checked box19941_22_gram176_checked

private def box19941_22_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram173_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_22_gram177_run0 : Option (Grid 12) := box19941_22_gram177_run0Rows.map Grid.ofRows
private theorem box19941_22_gram177_run0_eq : (box19941_22_gram173_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_22_gram177_run0 := by decide +kernel

private theorem box19941_22_gram177_run : box19941_22_gram173_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_22_gram177_run0 :=
  box19941_22_gram177_run0_eq

def box19941_22_gram177 : Tree 12 := .close 1 0xb031
private theorem box19941_22_gram177_checked : box19941_22_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram177_run (by decide +kernel)

def box19941_22_gram173 : Tree 12 := .split 1 0x81b3 1 11 (93948630028776) box19941_22_gram174 box19941_22_gram177
private theorem box19941_22_gram173_checked : box19941_22_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram171_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram173_run box19941_22_gram173_left_eq box19941_22_gram173_right_eq box19941_22_gram174_checked box19941_22_gram177_checked

def box19941_22_gram171 : Tree 12 := .split 0 0x0 3 11 (-147926880977798) box19941_22_gram172 box19941_22_gram173
theorem box19941_22_gram171_checked : box19941_22_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram147_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram171_run box19941_22_gram171_left_eq box19941_22_gram171_right_eq box19941_22_gram172_checked box19941_22_gram173_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
