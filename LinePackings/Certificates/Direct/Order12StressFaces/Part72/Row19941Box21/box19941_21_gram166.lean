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
private theorem box19941_21_gram166_run : box19941_21_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram2_right

private def box19941_21_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram2_right 0 0 1 11 (70675871172963) false).map Grid.toRows)
private def box19941_21_gram166_left : Option (Grid 12) := box19941_21_gram166_leftRows.map Grid.ofRows
private theorem box19941_21_gram166_left_eq : splitChild? row19941Orientation.signs box19941_21_gram2_right 0 0 1 11 (70675871172963) false = box19941_21_gram166_left := by decide +kernel

private def box19941_21_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram2_right 0 0 1 11 (70675871172963) true).map Grid.toRows)
private def box19941_21_gram166_right : Option (Grid 12) := box19941_21_gram166_rightRows.map Grid.ofRows
private theorem box19941_21_gram166_right_eq : splitChild? row19941Orientation.signs box19941_21_gram2_right 0 0 1 11 (70675871172963) true = box19941_21_gram166_right := by decide +kernel

private def box19941_21_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram166_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_21_gram167_run0 : Option (Grid 12) := box19941_21_gram167_run0Rows.map Grid.ofRows
private theorem box19941_21_gram167_run0_eq : (box19941_21_gram166_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_21_gram167_run0 := by decide +kernel

private theorem box19941_21_gram167_run : box19941_21_gram166_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_21_gram167_run0 :=
  box19941_21_gram167_run0_eq

private def box19941_21_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram167_run0 0 0 3 11 (-162126409134171) false).map Grid.toRows)
private def box19941_21_gram167_left : Option (Grid 12) := box19941_21_gram167_leftRows.map Grid.ofRows
private theorem box19941_21_gram167_left_eq : splitChild? row19941Orientation.signs box19941_21_gram167_run0 0 0 3 11 (-162126409134171) false = box19941_21_gram167_left := by decide +kernel

private def box19941_21_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram167_run0 0 0 3 11 (-162126409134171) true).map Grid.toRows)
private def box19941_21_gram167_right : Option (Grid 12) := box19941_21_gram167_rightRows.map Grid.ofRows
private theorem box19941_21_gram167_right_eq : splitChild? row19941Orientation.signs box19941_21_gram167_run0 0 0 3 11 (-162126409134171) true = box19941_21_gram167_right := by decide +kernel

private def box19941_21_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram167_left.bind (run row19941Orientation.signs 22 0xb1a7a1b4b1535362b48032102153536265718471874074bab4a763758173754184b074ba87b381b3b731b031))).map Grid.toRows)
private def box19941_21_gram168_run0 : Option (Grid 12) := box19941_21_gram168_run0Rows.map Grid.ofRows
private theorem box19941_21_gram168_run0_eq : (box19941_21_gram167_left.bind (run row19941Orientation.signs 22 0xb1a7a1b4b1535362b48032102153536265718471874074bab4a763758173754184b074ba87b381b3b731b031)) = box19941_21_gram168_run0 := by decide +kernel

private theorem box19941_21_gram168_run : box19941_21_gram167_left.bind (run row19941Orientation.signs 22 0xb1a7a1b4b1535362b48032102153536265718471874074bab4a763758173754184b074ba87b381b3b731b031) = box19941_21_gram168_run0 :=
  box19941_21_gram168_run0_eq

def box19941_21_gram168 : Tree 12 := .close 22 0xb1a7a1b4b1535362b48032102153536265718471874074bab4a763758173754184b074ba87b381b3b731b031
private theorem box19941_21_gram168_checked : box19941_21_gram168.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram167_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram168_run (by decide +kernel)

private theorem box19941_21_gram169_run : box19941_21_gram167_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram167_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram167_right

private def box19941_21_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram167_right 0 0 4 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram169_left : Option (Grid 12) := box19941_21_gram169_leftRows.map Grid.ofRows
private theorem box19941_21_gram169_left_eq : splitChild? row19941Orientation.signs box19941_21_gram167_right 0 0 4 11 (162126409134170) false = box19941_21_gram169_left := by decide +kernel

private def box19941_21_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram167_right 0 0 4 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram169_right : Option (Grid 12) := box19941_21_gram169_rightRows.map Grid.ofRows
private theorem box19941_21_gram169_right_eq : splitChild? row19941Orientation.signs box19941_21_gram167_right 0 0 4 11 (162126409134170) true = box19941_21_gram169_right := by decide +kernel

private def box19941_21_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram169_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_21_gram170_run0 : Option (Grid 12) := box19941_21_gram170_run0Rows.map Grid.ofRows
private theorem box19941_21_gram170_run0_eq : (box19941_21_gram169_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_21_gram170_run0 := by decide +kernel

private theorem box19941_21_gram170_run : box19941_21_gram169_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_21_gram170_run0 :=
  box19941_21_gram170_run0_eq

private def box19941_21_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram170_run0 0 0 3 11 (-139263774643869) false).map Grid.toRows)
private def box19941_21_gram170_left : Option (Grid 12) := box19941_21_gram170_leftRows.map Grid.ofRows
private theorem box19941_21_gram170_left_eq : splitChild? row19941Orientation.signs box19941_21_gram170_run0 0 0 3 11 (-139263774643869) false = box19941_21_gram170_left := by decide +kernel

private def box19941_21_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram170_run0 0 0 3 11 (-139263774643869) true).map Grid.toRows)
private def box19941_21_gram170_right : Option (Grid 12) := box19941_21_gram170_rightRows.map Grid.ofRows
private theorem box19941_21_gram170_right_eq : splitChild? row19941Orientation.signs box19941_21_gram170_run0 0 0 3 11 (-139263774643869) true = box19941_21_gram170_right := by decide +kernel

private def box19941_21_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram170_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731))).map Grid.toRows)
private def box19941_21_gram171_run0 : Option (Grid 12) := box19941_21_gram171_run0Rows.map Grid.ofRows
private theorem box19941_21_gram171_run0_eq : (box19941_21_gram170_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731)) = box19941_21_gram171_run0 := by decide +kernel

private theorem box19941_21_gram171_run : box19941_21_gram170_left.bind (run row19941Orientation.signs 7 0xb17474b1b471b74174ba71bab731) = box19941_21_gram171_run0 :=
  box19941_21_gram171_run0_eq

def box19941_21_gram171 : Tree 12 := .close 7 0xb17474b1b471b74174ba71bab731
private theorem box19941_21_gram171_checked : box19941_21_gram171.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram170_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram171_run (by decide +kernel)

private theorem box19941_21_gram172_run : box19941_21_gram170_right.bind (run row19941Orientation.signs 0 0x0) = box19941_21_gram170_right :=
  run_from_zero row19941Orientation.signs 0 box19941_21_gram170_right

private def box19941_21_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram170_right 0 0 1 11 (47813236682661) false).map Grid.toRows)
private def box19941_21_gram172_left : Option (Grid 12) := box19941_21_gram172_leftRows.map Grid.ofRows
private theorem box19941_21_gram172_left_eq : splitChild? row19941Orientation.signs box19941_21_gram170_right 0 0 1 11 (47813236682661) false = box19941_21_gram172_left := by decide +kernel

private def box19941_21_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram170_right 0 0 1 11 (47813236682661) true).map Grid.toRows)
private def box19941_21_gram172_right : Option (Grid 12) := box19941_21_gram172_rightRows.map Grid.ofRows
private theorem box19941_21_gram172_right_eq : splitChild? row19941Orientation.signs box19941_21_gram170_right 0 0 1 11 (47813236682661) true = box19941_21_gram172_right := by decide +kernel

private def box19941_21_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram172_left.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_21_gram173_run0 : Option (Grid 12) := box19941_21_gram173_run0Rows.map Grid.ofRows
private theorem box19941_21_gram173_run0_eq : (box19941_21_gram172_left.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_21_gram173_run0 := by decide +kernel

private theorem box19941_21_gram173_run : box19941_21_gram172_left.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_21_gram173_run0 :=
  box19941_21_gram173_run0_eq

private def box19941_21_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram173_run0 0 0 4 11 (139263774643868) false).map Grid.toRows)
private def box19941_21_gram173_left : Option (Grid 12) := box19941_21_gram173_leftRows.map Grid.ofRows
private theorem box19941_21_gram173_left_eq : splitChild? row19941Orientation.signs box19941_21_gram173_run0 0 0 4 11 (139263774643868) false = box19941_21_gram173_left := by decide +kernel

private def box19941_21_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram173_run0 0 0 4 11 (139263774643868) true).map Grid.toRows)
private def box19941_21_gram173_right : Option (Grid 12) := box19941_21_gram173_rightRows.map Grid.ofRows
private theorem box19941_21_gram173_right_eq : splitChild? row19941Orientation.signs box19941_21_gram173_run0 0 0 4 11 (139263774643868) true = box19941_21_gram173_right := by decide +kernel

private def box19941_21_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram173_left.bind (run row19941Orientation.signs 8 0x754154b774b575b475b371b3b7a1a1b4))).map Grid.toRows)
private def box19941_21_gram174_run0 : Option (Grid 12) := box19941_21_gram174_run0Rows.map Grid.ofRows
private theorem box19941_21_gram174_run0_eq : (box19941_21_gram173_left.bind (run row19941Orientation.signs 8 0x754154b774b575b475b371b3b7a1a1b4)) = box19941_21_gram174_run0 := by decide +kernel

private theorem box19941_21_gram174_run : box19941_21_gram173_left.bind (run row19941Orientation.signs 8 0x754154b774b575b475b371b3b7a1a1b4) = box19941_21_gram174_run0 :=
  box19941_21_gram174_run0_eq

def box19941_21_gram174 : Tree 12 := .close 8 0x754154b774b575b475b371b3b7a1a1b4
private theorem box19941_21_gram174_checked : box19941_21_gram174.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram173_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram174_run (by decide +kernel)

private def box19941_21_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram173_right.bind (run row19941Orientation.signs 6 0xb754b7a1754174baa1b454b1))).map Grid.toRows)
private def box19941_21_gram175_run0 : Option (Grid 12) := box19941_21_gram175_run0Rows.map Grid.ofRows
private theorem box19941_21_gram175_run0_eq : (box19941_21_gram173_right.bind (run row19941Orientation.signs 6 0xb754b7a1754174baa1b454b1)) = box19941_21_gram175_run0 := by decide +kernel

private theorem box19941_21_gram175_run : box19941_21_gram173_right.bind (run row19941Orientation.signs 6 0xb754b7a1754174baa1b454b1) = box19941_21_gram175_run0 :=
  box19941_21_gram175_run0_eq

def box19941_21_gram175 : Tree 12 := .close 6 0xb754b7a1754174baa1b454b1
private theorem box19941_21_gram175_checked : box19941_21_gram175.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram173_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram175_run (by decide +kernel)

def box19941_21_gram173 : Tree 12 := .split 2 0x74bab731 4 11 (139263774643868) box19941_21_gram174 box19941_21_gram175
private theorem box19941_21_gram173_checked : box19941_21_gram173.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram172_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram173_run box19941_21_gram173_left_eq box19941_21_gram173_right_eq box19941_21_gram174_checked box19941_21_gram175_checked

private def box19941_21_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram172_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731))).map Grid.toRows)
private def box19941_21_gram176_run0 : Option (Grid 12) := box19941_21_gram176_run0Rows.map Grid.ofRows
private theorem box19941_21_gram176_run0_eq : (box19941_21_gram172_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731)) = box19941_21_gram176_run0 := by decide +kernel

private theorem box19941_21_gram176_run : box19941_21_gram172_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71ba74b1b731) = box19941_21_gram176_run0 :=
  box19941_21_gram176_run0_eq

def box19941_21_gram176 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71ba74b1b731
private theorem box19941_21_gram176_checked : box19941_21_gram176.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram172_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram176_run (by decide +kernel)

def box19941_21_gram172 : Tree 12 := .split 0 0x0 1 11 (47813236682661) box19941_21_gram173 box19941_21_gram176
private theorem box19941_21_gram172_checked : box19941_21_gram172.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram170_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram172_run box19941_21_gram172_left_eq box19941_21_gram172_right_eq box19941_21_gram173_checked box19941_21_gram176_checked

def box19941_21_gram170 : Tree 12 := .split 1 0xa1b4 3 11 (-139263774643869) box19941_21_gram171 box19941_21_gram172
private theorem box19941_21_gram170_checked : box19941_21_gram170.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram169_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram170_run box19941_21_gram170_left_eq box19941_21_gram170_right_eq box19941_21_gram171_checked box19941_21_gram172_checked

private def box19941_21_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram169_right.bind (run row19941Orientation.signs 19 0x53626532632032102153536260525021213032102153536263756571754174ba54b1b731b1a4))).map Grid.toRows)
private def box19941_21_gram177_run0 : Option (Grid 12) := box19941_21_gram177_run0Rows.map Grid.ofRows
private theorem box19941_21_gram177_run0_eq : (box19941_21_gram169_right.bind (run row19941Orientation.signs 19 0x53626532632032102153536260525021213032102153536263756571754174ba54b1b731b1a4)) = box19941_21_gram177_run0 := by decide +kernel

private theorem box19941_21_gram177_run : box19941_21_gram169_right.bind (run row19941Orientation.signs 19 0x53626532632032102153536260525021213032102153536263756571754174ba54b1b731b1a4) = box19941_21_gram177_run0 :=
  box19941_21_gram177_run0_eq

def box19941_21_gram177 : Tree 12 := .close 19 0x53626532632032102153536260525021213032102153536263756571754174ba54b1b731b1a4
private theorem box19941_21_gram177_checked : box19941_21_gram177.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram169_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram177_run (by decide +kernel)

def box19941_21_gram169 : Tree 12 := .split 0 0x0 4 11 (162126409134170) box19941_21_gram170 box19941_21_gram177
private theorem box19941_21_gram169_checked : box19941_21_gram169.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram167_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram169_run box19941_21_gram169_left_eq box19941_21_gram169_right_eq box19941_21_gram170_checked box19941_21_gram177_checked

def box19941_21_gram167 : Tree 12 := .split 1 0x54b1 3 11 (-162126409134171) box19941_21_gram168 box19941_21_gram169
private theorem box19941_21_gram167_checked : box19941_21_gram167.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram166_left = true :=
  Tree.checkToFrom_split_eq box19941_21_gram167_run box19941_21_gram167_left_eq box19941_21_gram167_right_eq box19941_21_gram168_checked box19941_21_gram169_checked

private def box19941_21_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram166_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_21_gram178_run0 : Option (Grid 12) := box19941_21_gram178_run0Rows.map Grid.ofRows
private theorem box19941_21_gram178_run0_eq : (box19941_21_gram166_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_21_gram178_run0 := by decide +kernel

private theorem box19941_21_gram178_run : box19941_21_gram166_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_21_gram178_run0 :=
  box19941_21_gram178_run0_eq

private def box19941_21_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram178_run0 0 0 4 11 (162126409134170) false).map Grid.toRows)
private def box19941_21_gram178_left : Option (Grid 12) := box19941_21_gram178_leftRows.map Grid.ofRows
private theorem box19941_21_gram178_left_eq : splitChild? row19941Orientation.signs box19941_21_gram178_run0 0 0 4 11 (162126409134170) false = box19941_21_gram178_left := by decide +kernel

private def box19941_21_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_21_gram178_run0 0 0 4 11 (162126409134170) true).map Grid.toRows)
private def box19941_21_gram178_right : Option (Grid 12) := box19941_21_gram178_rightRows.map Grid.ofRows
private theorem box19941_21_gram178_right_eq : splitChild? row19941Orientation.signs box19941_21_gram178_run0 0 0 4 11 (162126409134170) true = box19941_21_gram178_right := by decide +kernel

private def box19941_21_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram178_left.bind (run row19941Orientation.signs 32 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a67491749074906264b1b6919271b051b741904174ba71bab6a764a797b4a1b4b7a46194b974a674b174a17491747253b741754174ba64a797b4b174b74174ba54b1b741))).map Grid.toRows)
private def box19941_21_gram179_run0 : Option (Grid 12) := box19941_21_gram179_run0Rows.map Grid.ofRows
private theorem box19941_21_gram179_run0_eq : (box19941_21_gram178_left.bind (run row19941Orientation.signs 32 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a67491749074906264b1b6919271b051b741904174ba71bab6a764a797b4a1b4b7a46194b974a674b174a17491747253b741754174ba64a797b4b174b74174ba54b1b741)) = box19941_21_gram179_run0 := by decide +kernel

private def box19941_21_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram179_run0.bind (run row19941Orientation.signs 17 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a6749174))).map Grid.toRows)
private def box19941_21_gram179_run32 : Option (Grid 12) := box19941_21_gram179_run32Rows.map Grid.ofRows
private theorem box19941_21_gram179_run32_eq : (box19941_21_gram179_run0.bind (run row19941Orientation.signs 17 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a6749174)) = box19941_21_gram179_run32 := by decide +kernel

private theorem box19941_21_gram179_run : box19941_21_gram178_left.bind (run row19941Orientation.signs 49 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a67491749074906264b1b6919271b051b741904174ba71bab6a764a797b4a1b4b7a46194b974a674b174a17491747253b741754174ba64a797b4b174b74174ba54b1b741) = box19941_21_gram179_run32 :=
  run_from_eq row19941Orientation.signs 32 17 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a67491749074906264b1b6919271b051b741904174ba71bab6a764a797b4a1b4b7a46194b974a674b174a17491747253b741754174ba64a797b4b174b74174ba54b1b741 box19941_21_gram179_run0_eq (box19941_21_gram179_run32_eq)

def box19941_21_gram179 : Tree 12 := .close 49 0x962121306120321061b92196917497619261612061b960b9b6a7b7a4b974a67491749074906264b1b6919271b051b741904174ba71bab6a764a797b4a1b4b7a46194b974a674b174a17491747253b741754174ba64a797b4b174b74174ba54b1b741
private theorem box19941_21_gram179_checked : box19941_21_gram179.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram178_left = true :=
  Tree.checkToFrom_close_eq box19941_21_gram179_run (by decide +kernel)

private def box19941_21_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_21_gram178_right.bind (run row19941Orientation.signs 3 0x974197b491b4))).map Grid.toRows)
private def box19941_21_gram180_run0 : Option (Grid 12) := box19941_21_gram180_run0Rows.map Grid.ofRows
private theorem box19941_21_gram180_run0_eq : (box19941_21_gram178_right.bind (run row19941Orientation.signs 3 0x974197b491b4)) = box19941_21_gram180_run0 := by decide +kernel

private theorem box19941_21_gram180_run : box19941_21_gram178_right.bind (run row19941Orientation.signs 3 0x974197b491b4) = box19941_21_gram180_run0 :=
  box19941_21_gram180_run0_eq

def box19941_21_gram180 : Tree 12 := .close 3 0x974197b491b4
private theorem box19941_21_gram180_checked : box19941_21_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram178_right = true :=
  Tree.checkToFrom_close_eq box19941_21_gram180_run (by decide +kernel)

def box19941_21_gram178 : Tree 12 := .split 2 0x74bab731 4 11 (162126409134170) box19941_21_gram179 box19941_21_gram180
private theorem box19941_21_gram178_checked : box19941_21_gram178.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram166_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram178_run box19941_21_gram178_left_eq box19941_21_gram178_right_eq box19941_21_gram179_checked box19941_21_gram180_checked

def box19941_21_gram166 : Tree 12 := .split 0 0x0 1 11 (70675871172963) box19941_21_gram167 box19941_21_gram178
theorem box19941_21_gram166_checked : box19941_21_gram166.checkToFrom row19941Orientation.signs (fun _ => false) box19941_21_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_21_gram166_run box19941_21_gram166_left_eq box19941_21_gram166_right_eq box19941_21_gram167_checked box19941_21_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
