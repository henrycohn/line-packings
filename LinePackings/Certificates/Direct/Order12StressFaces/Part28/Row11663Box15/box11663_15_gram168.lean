module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box15.Bounds

/-! # Gram checks for row 11663 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_15_gram168_run : box11663_15_gram146_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram146_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram146_right

private def box11663_15_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram146_right 0 0 3 11 (97309804089540) false).map Grid.toRows)
private def box11663_15_gram168_left : Option (Grid 12) := box11663_15_gram168_leftRows.map Grid.ofRows
private theorem box11663_15_gram168_left_eq : splitChild? row11663Orientation.signs box11663_15_gram146_right 0 0 3 11 (97309804089540) false = box11663_15_gram168_left := by decide +kernel

private def box11663_15_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram146_right 0 0 3 11 (97309804089540) true).map Grid.toRows)
private def box11663_15_gram168_right : Option (Grid 12) := box11663_15_gram168_rightRows.map Grid.ofRows
private theorem box11663_15_gram168_right_eq : splitChild? row11663Orientation.signs box11663_15_gram146_right 0 0 3 11 (97309804089540) true = box11663_15_gram168_right := by decide +kernel

private def box11663_15_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram168_left.bind (run row11663Orientation.signs 8 0xb230213072b632b0b23070b332b0b230))).map Grid.toRows)
private def box11663_15_gram169_run0 : Option (Grid 12) := box11663_15_gram169_run0Rows.map Grid.ofRows
private theorem box11663_15_gram169_run0_eq : (box11663_15_gram168_left.bind (run row11663Orientation.signs 8 0xb230213072b632b0b23070b332b0b230)) = box11663_15_gram169_run0 := by decide +kernel

private theorem box11663_15_gram169_run : box11663_15_gram168_left.bind (run row11663Orientation.signs 8 0xb230213072b632b0b23070b332b0b230) = box11663_15_gram169_run0 :=
  box11663_15_gram169_run0_eq

private def box11663_15_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram169_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram169_left : Option (Grid 12) := box11663_15_gram169_leftRows.map Grid.ofRows
private theorem box11663_15_gram169_left_eq : splitChild? row11663Orientation.signs box11663_15_gram169_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram169_left := by decide +kernel

private def box11663_15_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram169_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram169_right : Option (Grid 12) := box11663_15_gram169_rightRows.map Grid.ofRows
private theorem box11663_15_gram169_right_eq : splitChild? row11663Orientation.signs box11663_15_gram169_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram169_right := by decide +kernel

private def box11663_15_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram169_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3))).map Grid.toRows)
private def box11663_15_gram170_run0 : Option (Grid 12) := box11663_15_gram170_run0Rows.map Grid.ofRows
private theorem box11663_15_gram170_run0_eq : (box11663_15_gram169_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3)) = box11663_15_gram170_run0 := by decide +kernel

private theorem box11663_15_gram170_run : box11663_15_gram169_left.bind (run row11663Orientation.signs 4 0xa2b8a38782b687b3) = box11663_15_gram170_run0 :=
  box11663_15_gram170_run0_eq

private def box11663_15_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram170_run0 0 0 0 11 (192890811999156) false).map Grid.toRows)
private def box11663_15_gram170_left : Option (Grid 12) := box11663_15_gram170_leftRows.map Grid.ofRows
private theorem box11663_15_gram170_left_eq : splitChild? row11663Orientation.signs box11663_15_gram170_run0 0 0 0 11 (192890811999156) false = box11663_15_gram170_left := by decide +kernel

private def box11663_15_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram170_run0 0 0 0 11 (192890811999156) true).map Grid.toRows)
private def box11663_15_gram170_right : Option (Grid 12) := box11663_15_gram170_rightRows.map Grid.ofRows
private theorem box11663_15_gram170_right_eq : splitChild? row11663Orientation.signs box11663_15_gram170_run0 0 0 0 11 (192890811999156) true = box11663_15_gram170_right := by decide +kernel

private def box11663_15_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram170_left.bind (run row11663Orientation.signs 6 0xb280b23032a882b6b26332b0))).map Grid.toRows)
private def box11663_15_gram171_run0 : Option (Grid 12) := box11663_15_gram171_run0Rows.map Grid.ofRows
private theorem box11663_15_gram171_run0_eq : (box11663_15_gram170_left.bind (run row11663Orientation.signs 6 0xb280b23032a882b6b26332b0)) = box11663_15_gram171_run0 := by decide +kernel

private theorem box11663_15_gram171_run : box11663_15_gram170_left.bind (run row11663Orientation.signs 6 0xb280b23032a882b6b26332b0) = box11663_15_gram171_run0 :=
  box11663_15_gram171_run0_eq

def box11663_15_gram171 : Tree 12 := .close 6 0xb280b23032a882b6b26332b0
private theorem box11663_15_gram171_checked : box11663_15_gram171.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram170_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram171_run (by decide +kernel)

private def box11663_15_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram170_right.bind (run row11663Orientation.signs 11 0x312032a882b62183b2638172873272b032b0b230b320))).map Grid.toRows)
private def box11663_15_gram172_run0 : Option (Grid 12) := box11663_15_gram172_run0Rows.map Grid.ofRows
private theorem box11663_15_gram172_run0_eq : (box11663_15_gram170_right.bind (run row11663Orientation.signs 11 0x312032a882b62183b2638172873272b032b0b230b320)) = box11663_15_gram172_run0 := by decide +kernel

private theorem box11663_15_gram172_run : box11663_15_gram170_right.bind (run row11663Orientation.signs 11 0x312032a882b62183b2638172873272b032b0b230b320) = box11663_15_gram172_run0 :=
  box11663_15_gram172_run0_eq

def box11663_15_gram172 : Tree 12 := .close 11 0x312032a882b62183b2638172873272b032b0b230b320
private theorem box11663_15_gram172_checked : box11663_15_gram172.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram170_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram172_run (by decide +kernel)

def box11663_15_gram170 : Tree 12 := .split 4 0xa2b8a38782b687b3 0 11 (192890811999156) box11663_15_gram171 box11663_15_gram172
private theorem box11663_15_gram170_checked : box11663_15_gram170.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram169_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram170_run box11663_15_gram170_left_eq box11663_15_gram170_right_eq box11663_15_gram171_checked box11663_15_gram172_checked

private theorem box11663_15_gram173_run : box11663_15_gram169_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram169_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram169_right

private def box11663_15_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram169_right 0 0 0 11 (192890811999156) false).map Grid.toRows)
private def box11663_15_gram173_left : Option (Grid 12) := box11663_15_gram173_leftRows.map Grid.ofRows
private theorem box11663_15_gram173_left_eq : splitChild? row11663Orientation.signs box11663_15_gram169_right 0 0 0 11 (192890811999156) false = box11663_15_gram173_left := by decide +kernel

private def box11663_15_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram169_right 0 0 0 11 (192890811999156) true).map Grid.toRows)
private def box11663_15_gram173_right : Option (Grid 12) := box11663_15_gram173_rightRows.map Grid.ofRows
private theorem box11663_15_gram173_right_eq : splitChild? row11663Orientation.signs box11663_15_gram169_right 0 0 0 11 (192890811999156) true = box11663_15_gram173_right := by decide +kernel

private def box11663_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram173_left.bind (run row11663Orientation.signs 10 0x32b882b6b28682b332b0b280b23082b6b26332b0))).map Grid.toRows)
private def box11663_15_gram174_run0 : Option (Grid 12) := box11663_15_gram174_run0Rows.map Grid.ofRows
private theorem box11663_15_gram174_run0_eq : (box11663_15_gram173_left.bind (run row11663Orientation.signs 10 0x32b882b6b28682b332b0b280b23082b6b26332b0)) = box11663_15_gram174_run0 := by decide +kernel

private theorem box11663_15_gram174_run : box11663_15_gram173_left.bind (run row11663Orientation.signs 10 0x32b882b6b28682b332b0b280b23082b6b26332b0) = box11663_15_gram174_run0 :=
  box11663_15_gram174_run0_eq

def box11663_15_gram174 : Tree 12 := .close 10 0x32b882b6b28682b332b0b280b23082b6b26332b0
private theorem box11663_15_gram174_checked : box11663_15_gram174.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram173_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram174_run (by decide +kernel)

private def box11663_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram173_right.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230))).map Grid.toRows)
private def box11663_15_gram175_run0 : Option (Grid 12) := box11663_15_gram175_run0Rows.map Grid.ofRows
private theorem box11663_15_gram175_run0_eq : (box11663_15_gram173_right.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230)) = box11663_15_gram175_run0 := by decide +kernel

private theorem box11663_15_gram175_run : box11663_15_gram173_right.bind (run row11663Orientation.signs 5 0xb32032b6b26332b0b230) = box11663_15_gram175_run0 :=
  box11663_15_gram175_run0_eq

def box11663_15_gram175 : Tree 12 := .close 5 0xb32032b6b26332b0b230
private theorem box11663_15_gram175_checked : box11663_15_gram175.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram173_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram175_run (by decide +kernel)

def box11663_15_gram173 : Tree 12 := .split 0 0x0 0 11 (192890811999156) box11663_15_gram174 box11663_15_gram175
private theorem box11663_15_gram173_checked : box11663_15_gram173.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram169_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram173_run box11663_15_gram173_left_eq box11663_15_gram173_right_eq box11663_15_gram174_checked box11663_15_gram175_checked

def box11663_15_gram169 : Tree 12 := .split 8 0xb230213072b632b0b23070b332b0b230 8 11 (-93977199178330) box11663_15_gram170 box11663_15_gram173
private theorem box11663_15_gram169_checked : box11663_15_gram169.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram168_left = true :=
  Tree.checkToFrom_split_eq box11663_15_gram169_run box11663_15_gram169_left_eq box11663_15_gram169_right_eq box11663_15_gram170_checked box11663_15_gram173_checked

private def box11663_15_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram168_right.bind (run row11663Orientation.signs 7 0xb230213032b0b23063b732b0b130))).map Grid.toRows)
private def box11663_15_gram176_run0 : Option (Grid 12) := box11663_15_gram176_run0Rows.map Grid.ofRows
private theorem box11663_15_gram176_run0_eq : (box11663_15_gram168_right.bind (run row11663Orientation.signs 7 0xb230213032b0b23063b732b0b130)) = box11663_15_gram176_run0 := by decide +kernel

private theorem box11663_15_gram176_run : box11663_15_gram168_right.bind (run row11663Orientation.signs 7 0xb230213032b0b23063b732b0b130) = box11663_15_gram176_run0 :=
  box11663_15_gram176_run0_eq

private def box11663_15_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram176_run0 0 0 8 11 (-93977199178330) false).map Grid.toRows)
private def box11663_15_gram176_left : Option (Grid 12) := box11663_15_gram176_leftRows.map Grid.ofRows
private theorem box11663_15_gram176_left_eq : splitChild? row11663Orientation.signs box11663_15_gram176_run0 0 0 8 11 (-93977199178330) false = box11663_15_gram176_left := by decide +kernel

private def box11663_15_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram176_run0 0 0 8 11 (-93977199178330) true).map Grid.toRows)
private def box11663_15_gram176_right : Option (Grid 12) := box11663_15_gram176_rightRows.map Grid.ofRows
private theorem box11663_15_gram176_right_eq : splitChild? row11663Orientation.signs box11663_15_gram176_run0 0 0 8 11 (-93977199178330) true = box11663_15_gram176_right := by decide +kernel

private def box11663_15_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram176_left.bind (run row11663Orientation.signs 11 0x31828132823121303210218321303210218382b681b3))).map Grid.toRows)
private def box11663_15_gram177_run0 : Option (Grid 12) := box11663_15_gram177_run0Rows.map Grid.ofRows
private theorem box11663_15_gram177_run0_eq : (box11663_15_gram176_left.bind (run row11663Orientation.signs 11 0x31828132823121303210218321303210218382b681b3)) = box11663_15_gram177_run0 := by decide +kernel

private theorem box11663_15_gram177_run : box11663_15_gram176_left.bind (run row11663Orientation.signs 11 0x31828132823121303210218321303210218382b681b3) = box11663_15_gram177_run0 :=
  box11663_15_gram177_run0_eq

def box11663_15_gram177 : Tree 12 := .close 11 0x31828132823121303210218321303210218382b681b3
private theorem box11663_15_gram177_checked : box11663_15_gram177.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram176_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram177_run (by decide +kernel)

private theorem box11663_15_gram178_run : box11663_15_gram176_right.bind (run row11663Orientation.signs 0 0x0) = box11663_15_gram176_right :=
  run_from_zero row11663Orientation.signs 0 box11663_15_gram176_right

private def box11663_15_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram176_right 0 0 0 11 (192890811999156) false).map Grid.toRows)
private def box11663_15_gram178_left : Option (Grid 12) := box11663_15_gram178_leftRows.map Grid.ofRows
private theorem box11663_15_gram178_left_eq : splitChild? row11663Orientation.signs box11663_15_gram176_right 0 0 0 11 (192890811999156) false = box11663_15_gram178_left := by decide +kernel

private def box11663_15_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_15_gram176_right 0 0 0 11 (192890811999156) true).map Grid.toRows)
private def box11663_15_gram178_right : Option (Grid 12) := box11663_15_gram178_rightRows.map Grid.ofRows
private theorem box11663_15_gram178_right_eq : splitChild? row11663Orientation.signs box11663_15_gram176_right 0 0 0 11 (192890811999156) true = box11663_15_gram178_right := by decide +kernel

private def box11663_15_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram178_left.bind (run row11663Orientation.signs 18 0xb8628231b821b2802130321082b62183813232b0b280b230213082b681b3b26332b0b130))).map Grid.toRows)
private def box11663_15_gram179_run0 : Option (Grid 12) := box11663_15_gram179_run0Rows.map Grid.ofRows
private theorem box11663_15_gram179_run0_eq : (box11663_15_gram178_left.bind (run row11663Orientation.signs 18 0xb8628231b821b2802130321082b62183813232b0b280b230213082b681b3b26332b0b130)) = box11663_15_gram179_run0 := by decide +kernel

private theorem box11663_15_gram179_run : box11663_15_gram178_left.bind (run row11663Orientation.signs 18 0xb8628231b821b2802130321082b62183813232b0b280b230213082b681b3b26332b0b130) = box11663_15_gram179_run0 :=
  box11663_15_gram179_run0_eq

def box11663_15_gram179 : Tree 12 := .close 18 0xb8628231b821b2802130321082b62183813232b0b280b230213082b681b3b26332b0b130
private theorem box11663_15_gram179_checked : box11663_15_gram179.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram178_left = true :=
  Tree.checkToFrom_close_eq box11663_15_gram179_run (by decide +kernel)

private def box11663_15_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_15_gram178_right.bind (run row11663Orientation.signs 15 0x82312130321082b6218332b0b280b230213082b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_15_gram180_run0 : Option (Grid 12) := box11663_15_gram180_run0Rows.map Grid.ofRows
private theorem box11663_15_gram180_run0_eq : (box11663_15_gram178_right.bind (run row11663Orientation.signs 15 0x82312130321082b6218332b0b280b230213082b681b3b26332b0b230b130)) = box11663_15_gram180_run0 := by decide +kernel

private theorem box11663_15_gram180_run : box11663_15_gram178_right.bind (run row11663Orientation.signs 15 0x82312130321082b6218332b0b280b230213082b681b3b26332b0b230b130) = box11663_15_gram180_run0 :=
  box11663_15_gram180_run0_eq

def box11663_15_gram180 : Tree 12 := .close 15 0x82312130321082b6218332b0b280b230213082b681b3b26332b0b230b130
private theorem box11663_15_gram180_checked : box11663_15_gram180.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram178_right = true :=
  Tree.checkToFrom_close_eq box11663_15_gram180_run (by decide +kernel)

def box11663_15_gram178 : Tree 12 := .split 0 0x0 0 11 (192890811999156) box11663_15_gram179 box11663_15_gram180
private theorem box11663_15_gram178_checked : box11663_15_gram178.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram176_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram178_run box11663_15_gram178_left_eq box11663_15_gram178_right_eq box11663_15_gram179_checked box11663_15_gram180_checked

def box11663_15_gram176 : Tree 12 := .split 7 0xb230213032b0b23063b732b0b130 8 11 (-93977199178330) box11663_15_gram177 box11663_15_gram178
private theorem box11663_15_gram176_checked : box11663_15_gram176.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram168_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram176_run box11663_15_gram176_left_eq box11663_15_gram176_right_eq box11663_15_gram177_checked box11663_15_gram178_checked

def box11663_15_gram168 : Tree 12 := .split 0 0x0 3 11 (97309804089540) box11663_15_gram169 box11663_15_gram176
theorem box11663_15_gram168_checked : box11663_15_gram168.checkToFrom row11663Orientation.signs (fun _ => false) box11663_15_gram146_right = true :=
  Tree.checkToFrom_split_eq box11663_15_gram168_run box11663_15_gram168_left_eq box11663_15_gram168_right_eq box11663_15_gram169_checked box11663_15_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
