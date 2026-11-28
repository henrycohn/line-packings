module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_13_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram166_left.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
private def box12112_13_gram167_run0 : Option (Grid 12) := box12112_13_gram167_run0Rows.map Grid.ofRows
private theorem box12112_13_gram167_run0_eq : (box12112_13_gram166_left.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_13_gram167_run0 := by decide +kernel

private theorem box12112_13_gram167_run : box12112_13_gram166_left.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_13_gram167_run0 :=
  box12112_13_gram167_run0_eq

private def box12112_13_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram167_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram167_left : Option (Grid 12) := box12112_13_gram167_leftRows.map Grid.ofRows
private theorem box12112_13_gram167_left_eq : splitChild? row12112Orientation.signs box12112_13_gram167_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram167_left := by decide +kernel

private def box12112_13_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram167_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram167_right : Option (Grid 12) := box12112_13_gram167_rightRows.map Grid.ofRows
private theorem box12112_13_gram167_right_eq : splitChild? row12112Orientation.signs box12112_13_gram167_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram167_right := by decide +kernel

private theorem box12112_13_gram168_run : box12112_13_gram167_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram167_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram167_left

private def box12112_13_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram167_left 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram168_left : Option (Grid 12) := box12112_13_gram168_leftRows.map Grid.ofRows
private theorem box12112_13_gram168_left_eq : splitChild? row12112Orientation.signs box12112_13_gram167_left 0 0 2 3 (34875785829452) false = box12112_13_gram168_left := by decide +kernel

private def box12112_13_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram167_left 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram168_right : Option (Grid 12) := box12112_13_gram168_rightRows.map Grid.ofRows
private theorem box12112_13_gram168_right_eq : splitChild? row12112Orientation.signs box12112_13_gram167_left 0 0 2 3 (34875785829452) true = box12112_13_gram168_right := by decide +kernel

private def box12112_13_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram168_left.bind (run row12112Orientation.signs 4 0x4210865265322130))).map Grid.toRows)
private def box12112_13_gram169_run0 : Option (Grid 12) := box12112_13_gram169_run0Rows.map Grid.ofRows
private theorem box12112_13_gram169_run0_eq : (box12112_13_gram168_left.bind (run row12112Orientation.signs 4 0x4210865265322130)) = box12112_13_gram169_run0 := by decide +kernel

private theorem box12112_13_gram169_run : box12112_13_gram168_left.bind (run row12112Orientation.signs 4 0x4210865265322130) = box12112_13_gram169_run0 :=
  box12112_13_gram169_run0_eq

private def box12112_13_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram169_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram169_left : Option (Grid 12) := box12112_13_gram169_leftRows.map Grid.ofRows
private theorem box12112_13_gram169_left_eq : splitChild? row12112Orientation.signs box12112_13_gram169_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram169_left := by decide +kernel

private def box12112_13_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram169_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram169_right : Option (Grid 12) := box12112_13_gram169_rightRows.map Grid.ofRows
private theorem box12112_13_gram169_right_eq : splitChild? row12112Orientation.signs box12112_13_gram169_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram169_right := by decide +kernel

private def box12112_13_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram169_left.bind (run row12112Orientation.signs 3 0x726376836132))).map Grid.toRows)
private def box12112_13_gram170_run0 : Option (Grid 12) := box12112_13_gram170_run0Rows.map Grid.ofRows
private theorem box12112_13_gram170_run0_eq : (box12112_13_gram169_left.bind (run row12112Orientation.signs 3 0x726376836132)) = box12112_13_gram170_run0 := by decide +kernel

private theorem box12112_13_gram170_run : box12112_13_gram169_left.bind (run row12112Orientation.signs 3 0x726376836132) = box12112_13_gram170_run0 :=
  box12112_13_gram170_run0_eq

private def box12112_13_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram170_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram170_left : Option (Grid 12) := box12112_13_gram170_leftRows.map Grid.ofRows
private theorem box12112_13_gram170_left_eq : splitChild? row12112Orientation.signs box12112_13_gram170_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram170_left := by decide +kernel

private def box12112_13_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram170_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram170_right : Option (Grid 12) := box12112_13_gram170_rightRows.map Grid.ofRows
private theorem box12112_13_gram170_right_eq : splitChild? row12112Orientation.signs box12112_13_gram170_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram170_right := by decide +kernel

private def box12112_13_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram170_left.bind (run row12112Orientation.signs 11 0xb563b372b263b163b372b263b372b276768372838632))).map Grid.toRows)
private def box12112_13_gram171_run0 : Option (Grid 12) := box12112_13_gram171_run0Rows.map Grid.ofRows
private theorem box12112_13_gram171_run0_eq : (box12112_13_gram170_left.bind (run row12112Orientation.signs 11 0xb563b372b263b163b372b263b372b276768372838632)) = box12112_13_gram171_run0 := by decide +kernel

private theorem box12112_13_gram171_run : box12112_13_gram170_left.bind (run row12112Orientation.signs 11 0xb563b372b263b163b372b263b372b276768372838632) = box12112_13_gram171_run0 :=
  box12112_13_gram171_run0_eq

private def box12112_13_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram171_run0 0 0 2 3 (27740449083257) false).map Grid.toRows)
private def box12112_13_gram171_left : Option (Grid 12) := box12112_13_gram171_leftRows.map Grid.ofRows
private theorem box12112_13_gram171_left_eq : splitChild? row12112Orientation.signs box12112_13_gram171_run0 0 0 2 3 (27740449083257) false = box12112_13_gram171_left := by decide +kernel

private def box12112_13_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram171_run0 0 0 2 3 (27740449083257) true).map Grid.toRows)
private def box12112_13_gram171_right : Option (Grid 12) := box12112_13_gram171_rightRows.map Grid.ofRows
private theorem box12112_13_gram171_right_eq : splitChild? row12112Orientation.signs box12112_13_gram171_run0 0 0 2 3 (27740449083257) true = box12112_13_gram171_right := by decide +kernel

private def box12112_13_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram171_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b5635163b37291727532653292867283b26381635382b3728632b13261322130))).map Grid.toRows)
private def box12112_13_gram172_run0 : Option (Grid 12) := box12112_13_gram172_run0Rows.map Grid.ofRows
private theorem box12112_13_gram172_run0_eq : (box12112_13_gram171_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b5635163b37291727532653292867283b26381635382b3728632b13261322130)) = box12112_13_gram172_run0 := by decide +kernel

private theorem box12112_13_gram172_run : box12112_13_gram171_left.bind (run row12112Orientation.signs 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b5635163b37291727532653292867283b26381635382b3728632b13261322130) = box12112_13_gram172_run0 :=
  box12112_13_gram172_run0_eq

def box12112_13_gram172 : Tree 12 := .close 25 0x51baa1b8a187a8b5a7b5b1a5a194b873b863b5635163b37291727532653292867283b26381635382b3728632b13261322130
private theorem box12112_13_gram172_checked : box12112_13_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram171_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram172_run (by decide +kernel)

private def box12112_13_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram171_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_13_gram173_run0 : Option (Grid 12) := box12112_13_gram173_run0Rows.map Grid.ofRows
private theorem box12112_13_gram173_run0_eq : (box12112_13_gram171_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_13_gram173_run0 := by decide +kernel

private theorem box12112_13_gram173_run : box12112_13_gram171_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_13_gram173_run0 :=
  box12112_13_gram173_run0_eq

def box12112_13_gram173 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_13_gram173_checked : box12112_13_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram171_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram173_run (by decide +kernel)

def box12112_13_gram171 : Tree 12 := .split 11 0xb563b372b263b163b372b263b372b276768372838632 2 3 (27740449083257) box12112_13_gram172 box12112_13_gram173
private theorem box12112_13_gram171_checked : box12112_13_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram171_run box12112_13_gram171_left_eq box12112_13_gram171_right_eq box12112_13_gram172_checked box12112_13_gram173_checked

private def box12112_13_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram170_right.bind (run row12112Orientation.signs 28 0x51baa1b8b1a5a182b532b132a2b8a8b5b873b263b372b832b532a285b263b372b263b1635163b37265328132b27676837283816353828632))).map Grid.toRows)
private def box12112_13_gram174_run0 : Option (Grid 12) := box12112_13_gram174_run0Rows.map Grid.ofRows
private theorem box12112_13_gram174_run0_eq : (box12112_13_gram170_right.bind (run row12112Orientation.signs 28 0x51baa1b8b1a5a182b532b132a2b8a8b5b873b263b372b832b532a285b263b372b263b1635163b37265328132b27676837283816353828632)) = box12112_13_gram174_run0 := by decide +kernel

private theorem box12112_13_gram174_run : box12112_13_gram170_right.bind (run row12112Orientation.signs 28 0x51baa1b8b1a5a182b532b132a2b8a8b5b873b263b372b832b532a285b263b372b263b1635163b37265328132b27676837283816353828632) = box12112_13_gram174_run0 :=
  box12112_13_gram174_run0_eq

def box12112_13_gram174 : Tree 12 := .close 28 0x51baa1b8b1a5a182b532b132a2b8a8b5b873b263b372b832b532a285b263b372b263b1635163b37265328132b27676837283816353828632
private theorem box12112_13_gram174_checked : box12112_13_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram170_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram174_run (by decide +kernel)

def box12112_13_gram170 : Tree 12 := .split 3 0x726376836132 2 8 (-148321177565175) box12112_13_gram171 box12112_13_gram174
private theorem box12112_13_gram170_checked : box12112_13_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram170_run box12112_13_gram170_left_eq box12112_13_gram170_right_eq box12112_13_gram171_checked box12112_13_gram174_checked

private def box12112_13_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram169_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3767683728372638632b16576835163865265326132))).map Grid.toRows)
private def box12112_13_gram175_run0 : Option (Grid 12) := box12112_13_gram175_run0Rows.map Grid.ofRows
private theorem box12112_13_gram175_run0_eq : (box12112_13_gram169_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3767683728372638632b16576835163865265326132)) = box12112_13_gram175_run0 := by decide +kernel

private theorem box12112_13_gram175_run : box12112_13_gram169_right.bind (run row12112Orientation.signs 14 0xb263b372b263b3767683728372638632b16576835163865265326132) = box12112_13_gram175_run0 :=
  box12112_13_gram175_run0_eq

private def box12112_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram175_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram175_left : Option (Grid 12) := box12112_13_gram175_leftRows.map Grid.ofRows
private theorem box12112_13_gram175_left_eq : splitChild? row12112Orientation.signs box12112_13_gram175_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram175_left := by decide +kernel

private def box12112_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram175_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram175_right : Option (Grid 12) := box12112_13_gram175_rightRows.map Grid.ofRows
private theorem box12112_13_gram175_right_eq : splitChild? row12112Orientation.signs box12112_13_gram175_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram175_right := by decide +kernel

private def box12112_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram175_left.bind (run row12112Orientation.signs 10 0x54bab563b263b372b263b372b263b372a2857283))).map Grid.toRows)
private def box12112_13_gram176_run0 : Option (Grid 12) := box12112_13_gram176_run0Rows.map Grid.ofRows
private theorem box12112_13_gram176_run0_eq : (box12112_13_gram175_left.bind (run row12112Orientation.signs 10 0x54bab563b263b372b263b372b263b372a2857283)) = box12112_13_gram176_run0 := by decide +kernel

private theorem box12112_13_gram176_run : box12112_13_gram175_left.bind (run row12112Orientation.signs 10 0x54bab563b263b372b263b372b263b372a2857283) = box12112_13_gram176_run0 :=
  box12112_13_gram176_run0_eq

private def box12112_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram176_run0 0 0 2 3 (27740449083257) false).map Grid.toRows)
private def box12112_13_gram176_left : Option (Grid 12) := box12112_13_gram176_leftRows.map Grid.ofRows
private theorem box12112_13_gram176_left_eq : splitChild? row12112Orientation.signs box12112_13_gram176_run0 0 0 2 3 (27740449083257) false = box12112_13_gram176_left := by decide +kernel

private def box12112_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram176_run0 0 0 2 3 (27740449083257) true).map Grid.toRows)
private def box12112_13_gram176_right : Option (Grid 12) := box12112_13_gram176_rightRows.map Grid.ofRows
private theorem box12112_13_gram176_right_eq : splitChild? row12112Orientation.signs box12112_13_gram176_run0 0 0 2 3 (27740449083257) true = box12112_13_gram176_right := by decide +kernel

private def box12112_13_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram176_left.bind (run row12112Orientation.signs 24 0x31b6b1a4b372a152b432b1324251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432613242512130))).map Grid.toRows)
private def box12112_13_gram177_run0 : Option (Grid 12) := box12112_13_gram177_run0Rows.map Grid.ofRows
private theorem box12112_13_gram177_run0_eq : (box12112_13_gram176_left.bind (run row12112Orientation.signs 24 0x31b6b1a4b372a152b432b1324251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432613242512130)) = box12112_13_gram177_run0 := by decide +kernel

private theorem box12112_13_gram177_run : box12112_13_gram176_left.bind (run row12112Orientation.signs 24 0x31b6b1a4b372a152b432b1324251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432613242512130) = box12112_13_gram177_run0 :=
  box12112_13_gram177_run0_eq

def box12112_13_gram177 : Tree 12 := .close 24 0x31b6b1a4b372a152b432b1324251421054baa2b8a8b57283b873b563b26351635382b372b8326532b432613242512130
private theorem box12112_13_gram177_checked : box12112_13_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram176_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram177_run (by decide +kernel)

private def box12112_13_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram176_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_13_gram178_run0 : Option (Grid 12) := box12112_13_gram178_run0Rows.map Grid.ofRows
private theorem box12112_13_gram178_run0_eq : (box12112_13_gram176_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_13_gram178_run0 := by decide +kernel

private theorem box12112_13_gram178_run : box12112_13_gram176_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_13_gram178_run0 :=
  box12112_13_gram178_run0_eq

def box12112_13_gram178 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_13_gram178_checked : box12112_13_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram176_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram178_run (by decide +kernel)

def box12112_13_gram176 : Tree 12 := .split 10 0x54bab563b263b372b263b372b263b372a2857283 2 3 (27740449083257) box12112_13_gram177 box12112_13_gram178
private theorem box12112_13_gram176_checked : box12112_13_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram175_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram176_run box12112_13_gram176_left_eq box12112_13_gram176_right_eq box12112_13_gram177_checked box12112_13_gram178_checked

private def box12112_13_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram175_right.bind (run row12112Orientation.signs 22 0x51baa1b8b1a5b873b5638163b372a152b1325132a2b85386a8b5b873b563b263b372b8327283b263b3728632))).map Grid.toRows)
private def box12112_13_gram179_run0 : Option (Grid 12) := box12112_13_gram179_run0Rows.map Grid.ofRows
private theorem box12112_13_gram179_run0_eq : (box12112_13_gram175_right.bind (run row12112Orientation.signs 22 0x51baa1b8b1a5b873b5638163b372a152b1325132a2b85386a8b5b873b563b263b372b8327283b263b3728632)) = box12112_13_gram179_run0 := by decide +kernel

private theorem box12112_13_gram179_run : box12112_13_gram175_right.bind (run row12112Orientation.signs 22 0x51baa1b8b1a5b873b5638163b372a152b1325132a2b85386a8b5b873b563b263b372b8327283b263b3728632) = box12112_13_gram179_run0 :=
  box12112_13_gram179_run0_eq

def box12112_13_gram179 : Tree 12 := .close 22 0x51baa1b8b1a5b873b5638163b372a152b1325132a2b85386a8b5b873b563b263b372b8327283b263b3728632
private theorem box12112_13_gram179_checked : box12112_13_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram179_run (by decide +kernel)

def box12112_13_gram175 : Tree 12 := .split 14 0xb263b372b263b3767683728372638632b16576835163865265326132 2 8 (-148321177565175) box12112_13_gram176 box12112_13_gram179
private theorem box12112_13_gram175_checked : box12112_13_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram175_run box12112_13_gram175_left_eq box12112_13_gram175_right_eq box12112_13_gram176_checked box12112_13_gram179_checked

def box12112_13_gram169 : Tree 12 := .split 4 0x4210865265322130 3 6 (-21243586937877) box12112_13_gram170 box12112_13_gram175
private theorem box12112_13_gram169_checked : box12112_13_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram169_run box12112_13_gram169_left_eq box12112_13_gram169_right_eq box12112_13_gram170_checked box12112_13_gram175_checked

private def box12112_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram168_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327521728372638652653251322130))).map Grid.toRows)
private def box12112_13_gram180_run0 : Option (Grid 12) := box12112_13_gram180_run0Rows.map Grid.ofRows
private theorem box12112_13_gram180_run0_eq : (box12112_13_gram168_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327521728372638652653251322130)) = box12112_13_gram180_run0 := by decide +kernel

private theorem box12112_13_gram180_run : box12112_13_gram168_right.bind (run row12112Orientation.signs 13 0x7132927172857532728575327521728372638652653251322130) = box12112_13_gram180_run0 :=
  box12112_13_gram180_run0_eq

private def box12112_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram180_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram180_left : Option (Grid 12) := box12112_13_gram180_leftRows.map Grid.ofRows
private theorem box12112_13_gram180_left_eq : splitChild? row12112Orientation.signs box12112_13_gram180_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram180_left := by decide +kernel

private def box12112_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram180_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram180_right : Option (Grid 12) := box12112_13_gram180_rightRows.map Grid.ofRows
private theorem box12112_13_gram180_right_eq : splitChild? row12112Orientation.signs box12112_13_gram180_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram180_right := by decide +kernel

private def box12112_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram180_left.bind (run row12112Orientation.signs 7 0x5032506393629062653261326032))).map Grid.toRows)
private def box12112_13_gram181_run0 : Option (Grid 12) := box12112_13_gram181_run0Rows.map Grid.ofRows
private theorem box12112_13_gram181_run0_eq : (box12112_13_gram180_left.bind (run row12112Orientation.signs 7 0x5032506393629062653261326032)) = box12112_13_gram181_run0 := by decide +kernel

private theorem box12112_13_gram181_run : box12112_13_gram180_left.bind (run row12112Orientation.signs 7 0x5032506393629062653261326032) = box12112_13_gram181_run0 :=
  box12112_13_gram181_run0_eq

private def box12112_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram181_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram181_left : Option (Grid 12) := box12112_13_gram181_leftRows.map Grid.ofRows
private theorem box12112_13_gram181_left_eq : splitChild? row12112Orientation.signs box12112_13_gram181_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram181_left := by decide +kernel

private def box12112_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram181_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram181_right : Option (Grid 12) := box12112_13_gram181_rightRows.map Grid.ofRows
private theorem box12112_13_gram181_right_eq : splitChild? row12112Orientation.signs box12112_13_gram181_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram181_right := by decide +kernel

private def box12112_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram181_left.bind (run row12112Orientation.signs 26 0x81646483846381638692849192714361619882968196928672859183816386929362753271324391927192867283918386328132))).map Grid.toRows)
private def box12112_13_gram182_run0 : Option (Grid 12) := box12112_13_gram182_run0Rows.map Grid.ofRows
private theorem box12112_13_gram182_run0_eq : (box12112_13_gram181_left.bind (run row12112Orientation.signs 26 0x81646483846381638692849192714361619882968196928672859183816386929362753271324391927192867283918386328132)) = box12112_13_gram182_run0 := by decide +kernel

private theorem box12112_13_gram182_run : box12112_13_gram181_left.bind (run row12112Orientation.signs 26 0x81646483846381638692849192714361619882968196928672859183816386929362753271324391927192867283918386328132) = box12112_13_gram182_run0 :=
  box12112_13_gram182_run0_eq

def box12112_13_gram182 : Tree 12 := .close 26 0x81646483846381638692849192714361619882968196928672859183816386929362753271324391927192867283918386328132
private theorem box12112_13_gram182_checked : box12112_13_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram182_run (by decide +kernel)

private def box12112_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram181_right.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263b37240814031869064809086b2767683806384914391907186909065918395829562936281329271907192868163863271327032728391835082865280528132))).map Grid.toRows)
private def box12112_13_gram183_run0 : Option (Grid 12) := box12112_13_gram183_run0Rows.map Grid.ofRows
private theorem box12112_13_gram183_run0_eq : (box12112_13_gram181_right.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263b37240814031869064809086b2767683806384914391907186909065918395829562936281329271907192868163863271327032728391835082865280528132)) = box12112_13_gram183_run0 := by decide +kernel

private def box12112_13_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram183_run0.bind (run row12112Orientation.signs 16 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263))).map Grid.toRows)
private def box12112_13_gram183_run32 : Option (Grid 12) := box12112_13_gram183_run32Rows.map Grid.ofRows
private theorem box12112_13_gram183_run32_eq : (box12112_13_gram183_run0.bind (run row12112Orientation.signs 16 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263)) = box12112_13_gram183_run32 := by decide +kernel

private theorem box12112_13_gram183_run : box12112_13_gram181_right.bind (run row12112Orientation.signs 48 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263b37240814031869064809086b2767683806384914391907186909065918395829562936281329271907192868163863271327032728391835082865280528132) = box12112_13_gram183_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263b37240814031869064809086b2767683806384914391907186909065918395829562936281329271907192868163863271327032728391835082865280528132 box12112_13_gram183_run0_eq (box12112_13_gram183_run32_eq)

def box12112_13_gram183 : Tree 12 := .close 48 0x42b3b263426343b2b372b432648142814321849064804210429681969286b263b37240814031869064809086b2767683806384914391907186909065918395829562936281329271907192868163863271327032728391835082865280528132
private theorem box12112_13_gram183_checked : box12112_13_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram181_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram183_run (by decide +kernel)

def box12112_13_gram181 : Tree 12 := .split 7 0x5032506393629062653261326032 2 8 (-148321177565175) box12112_13_gram182 box12112_13_gram183
private theorem box12112_13_gram181_checked : box12112_13_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram181_run box12112_13_gram181_left_eq box12112_13_gram181_right_eq box12112_13_gram182_checked box12112_13_gram183_checked

private def box12112_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram180_right.bind (run row12112Orientation.signs 8 0xa0525032b16550638652653261326032))).map Grid.toRows)
private def box12112_13_gram184_run0 : Option (Grid 12) := box12112_13_gram184_run0Rows.map Grid.ofRows
private theorem box12112_13_gram184_run0_eq : (box12112_13_gram180_right.bind (run row12112Orientation.signs 8 0xa0525032b16550638652653261326032)) = box12112_13_gram184_run0 := by decide +kernel

private theorem box12112_13_gram184_run : box12112_13_gram180_right.bind (run row12112Orientation.signs 8 0xa0525032b16550638652653261326032) = box12112_13_gram184_run0 :=
  box12112_13_gram184_run0_eq

private def box12112_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram184_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram184_left : Option (Grid 12) := box12112_13_gram184_leftRows.map Grid.ofRows
private theorem box12112_13_gram184_left_eq : splitChild? row12112Orientation.signs box12112_13_gram184_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram184_left := by decide +kernel

private def box12112_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram184_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram184_right : Option (Grid 12) := box12112_13_gram184_rightRows.map Grid.ofRows
private theorem box12112_13_gram184_right_eq : splitChild? row12112Orientation.signs box12112_13_gram184_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram184_right := by decide +kernel

private def box12112_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram184_left.bind (run row12112Orientation.signs 19 0x6194648186906480849190718196819391839362906271327032927192867283805286328132))).map Grid.toRows)
private def box12112_13_gram185_run0 : Option (Grid 12) := box12112_13_gram185_run0Rows.map Grid.ofRows
private theorem box12112_13_gram185_run0_eq : (box12112_13_gram184_left.bind (run row12112Orientation.signs 19 0x6194648186906480849190718196819391839362906271327032927192867283805286328132)) = box12112_13_gram185_run0 := by decide +kernel

private theorem box12112_13_gram185_run : box12112_13_gram184_left.bind (run row12112Orientation.signs 19 0x6194648186906480849190718196819391839362906271327032927192867283805286328132) = box12112_13_gram185_run0 :=
  box12112_13_gram185_run0_eq

def box12112_13_gram185 : Tree 12 := .close 19 0x6194648186906480849190718196819391839362906271327032927192867283805286328132
private theorem box12112_13_gram185_checked : box12112_13_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram185_run (by decide +kernel)

private def box12112_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram184_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172b321b1a5b563b263b372a1949183b263b37293629286b2767683863271327283508286528132))).map Grid.toRows)
private def box12112_13_gram186_run0 : Option (Grid 12) := box12112_13_gram186_run0Rows.map Grid.ofRows
private theorem box12112_13_gram186_run0_eq : (box12112_13_gram184_right.bind (run row12112Orientation.signs 32 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172b321b1a5b563b263b372a1949183b263b37293629286b2767683863271327283508286528132)) = box12112_13_gram186_run0 := by decide +kernel

private def box12112_13_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram186_run0.bind (run row12112Orientation.signs 3 0xa0525032a2b1))).map Grid.toRows)
private def box12112_13_gram186_run32 : Option (Grid 12) := box12112_13_gram186_run32Rows.map Grid.ofRows
private theorem box12112_13_gram186_run32_eq : (box12112_13_gram186_run0.bind (run row12112Orientation.signs 3 0xa0525032a2b1)) = box12112_13_gram186_run32 := by decide +kernel

private theorem box12112_13_gram186_run : box12112_13_gram184_right.bind (run row12112Orientation.signs 35 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172b321b1a5b563b263b372a1949183b263b37293629286b2767683863271327283508286528132) = box12112_13_gram186_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172b321b1a5b563b263b372a1949183b263b37293629286b2767683863271327283508286528132 box12112_13_gram186_run0_eq (box12112_13_gram186_run32_eq)

def box12112_13_gram186 : Tree 12 := .close 35 0xa0525032a2b1a0515321a15051baa0b8a8b5b1a5b873b563b263b063b372b172b321b1a5b563b263b372a1949183b263b37293629286b2767683863271327283508286528132
private theorem box12112_13_gram186_checked : box12112_13_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram186_run (by decide +kernel)

def box12112_13_gram184 : Tree 12 := .split 8 0xa0525032b16550638652653261326032 2 8 (-148321177565175) box12112_13_gram185 box12112_13_gram186
private theorem box12112_13_gram184_checked : box12112_13_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram184_run box12112_13_gram184_left_eq box12112_13_gram184_right_eq box12112_13_gram185_checked box12112_13_gram186_checked

def box12112_13_gram180 : Tree 12 := .split 13 0x7132927172857532728575327521728372638652653251322130 3 6 (-21243586937877) box12112_13_gram181 box12112_13_gram184
private theorem box12112_13_gram180_checked : box12112_13_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram180_run box12112_13_gram180_left_eq box12112_13_gram180_right_eq box12112_13_gram181_checked box12112_13_gram184_checked

def box12112_13_gram168 : Tree 12 := .split 0 0x0 2 3 (34875785829452) box12112_13_gram169 box12112_13_gram180
private theorem box12112_13_gram168_checked : box12112_13_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram168_run box12112_13_gram168_left_eq box12112_13_gram168_right_eq box12112_13_gram169_checked box12112_13_gram180_checked

private def box12112_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram167_right.bind (run row12112Orientation.signs 3 0x726376838652))).map Grid.toRows)
private def box12112_13_gram187_run0 : Option (Grid 12) := box12112_13_gram187_run0Rows.map Grid.ofRows
private theorem box12112_13_gram187_run0_eq : (box12112_13_gram167_right.bind (run row12112Orientation.signs 3 0x726376838652)) = box12112_13_gram187_run0 := by decide +kernel

private theorem box12112_13_gram187_run : box12112_13_gram167_right.bind (run row12112Orientation.signs 3 0x726376838652) = box12112_13_gram187_run0 :=
  box12112_13_gram187_run0_eq

private def box12112_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram187_run0 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram187_left : Option (Grid 12) := box12112_13_gram187_leftRows.map Grid.ofRows
private theorem box12112_13_gram187_left_eq : splitChild? row12112Orientation.signs box12112_13_gram187_run0 0 0 2 3 (34875785829452) false = box12112_13_gram187_left := by decide +kernel

private def box12112_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram187_run0 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram187_right : Option (Grid 12) := box12112_13_gram187_rightRows.map Grid.ofRows
private theorem box12112_13_gram187_right_eq : splitChild? row12112Orientation.signs box12112_13_gram187_run0 0 0 2 3 (34875785829452) true = box12112_13_gram187_right := by decide +kernel

private def box12112_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram187_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b263b832b3875386b873b263b372b8326532b263b3728132b276b165768372838163538286322130))).map Grid.toRows)
private def box12112_13_gram188_run0 : Option (Grid 12) := box12112_13_gram188_run0Rows.map Grid.ofRows
private theorem box12112_13_gram188_run0_eq : (box12112_13_gram187_left.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b263b832b3875386b873b263b372b8326532b263b3728132b276b165768372838163538286322130)) = box12112_13_gram188_run0 := by decide +kernel

private def box12112_13_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram188_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a187a8b5))).map Grid.toRows)
private def box12112_13_gram188_run32 : Option (Grid 12) := box12112_13_gram188_run32Rows.map Grid.ofRows
private theorem box12112_13_gram188_run32_eq : (box12112_13_gram188_run0.bind (run row12112Orientation.signs 4 0x51baa1b8a187a8b5)) = box12112_13_gram188_run32 := by decide +kernel

private theorem box12112_13_gram188_run : box12112_13_gram187_left.bind (run row12112Orientation.signs 36 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b263b832b3875386b873b263b372b8326532b263b3728132b276b165768372838163538286322130) = box12112_13_gram188_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b263b832b3875386b873b263b372b8326532b263b3728132b276b165768372838163538286322130 box12112_13_gram188_run0_eq (box12112_13_gram188_run32_eq)

def box12112_13_gram188 : Tree 12 := .close 36 0x51baa1b8a187a8b5b873b832b532b1325132a7b8b3875386a8b586b3b873b563b263b832b3875386b873b263b372b8326532b263b3728132b276b165768372838163538286322130
private theorem box12112_13_gram188_checked : box12112_13_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram188_run (by decide +kernel)

private def box12112_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram187_right.bind (run row12112Orientation.signs 18 0x76b3b263b372b263b372b263b372b263b372b276b1657683728381635382863261322130))).map Grid.toRows)
private def box12112_13_gram189_run0 : Option (Grid 12) := box12112_13_gram189_run0Rows.map Grid.ofRows
private theorem box12112_13_gram189_run0_eq : (box12112_13_gram187_right.bind (run row12112Orientation.signs 18 0x76b3b263b372b263b372b263b372b263b372b276b1657683728381635382863261322130)) = box12112_13_gram189_run0 := by decide +kernel

private theorem box12112_13_gram189_run : box12112_13_gram187_right.bind (run row12112Orientation.signs 18 0x76b3b263b372b263b372b263b372b263b372b276b1657683728381635382863261322130) = box12112_13_gram189_run0 :=
  box12112_13_gram189_run0_eq

private def box12112_13_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram189_run0 0 0 3 6 (-21243586937877) false).map Grid.toRows)
private def box12112_13_gram189_left : Option (Grid 12) := box12112_13_gram189_leftRows.map Grid.ofRows
private theorem box12112_13_gram189_left_eq : splitChild? row12112Orientation.signs box12112_13_gram189_run0 0 0 3 6 (-21243586937877) false = box12112_13_gram189_left := by decide +kernel

private def box12112_13_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram189_run0 0 0 3 6 (-21243586937877) true).map Grid.toRows)
private def box12112_13_gram189_right : Option (Grid 12) := box12112_13_gram189_rightRows.map Grid.ofRows
private theorem box12112_13_gram189_right_eq : splitChild? row12112Orientation.signs box12112_13_gram189_run0 0 0 3 6 (-21243586937877) true = box12112_13_gram189_right := by decide +kernel

private def box12112_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram189_left.bind (run row12112Orientation.signs 19 0xa8b5a28576b3b873b563b263b372b5325386a8b5b8738673b563b2637263b372b832653276b3))).map Grid.toRows)
private def box12112_13_gram190_run0 : Option (Grid 12) := box12112_13_gram190_run0Rows.map Grid.ofRows
private theorem box12112_13_gram190_run0_eq : (box12112_13_gram189_left.bind (run row12112Orientation.signs 19 0xa8b5a28576b3b873b563b263b372b5325386a8b5b8738673b563b2637263b372b832653276b3)) = box12112_13_gram190_run0 := by decide +kernel

private theorem box12112_13_gram190_run : box12112_13_gram189_left.bind (run row12112Orientation.signs 19 0xa8b5a28576b3b873b563b263b372b5325386a8b5b8738673b563b2637263b372b832653276b3) = box12112_13_gram190_run0 :=
  box12112_13_gram190_run0_eq

private def box12112_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram190_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram190_left : Option (Grid 12) := box12112_13_gram190_leftRows.map Grid.ofRows
private theorem box12112_13_gram190_left_eq : splitChild? row12112Orientation.signs box12112_13_gram190_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram190_left := by decide +kernel

private def box12112_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram190_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram190_right : Option (Grid 12) := box12112_13_gram190_rightRows.map Grid.ofRows
private theorem box12112_13_gram190_right_eq : splitChild? row12112Orientation.signs box12112_13_gram190_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram190_right := by decide +kernel

private def box12112_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram190_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a1526532b132713251329286a285728353828632))).map Grid.toRows)
private def box12112_13_gram191_run0 : Option (Grid 12) := box12112_13_gram191_run0Rows.map Grid.ofRows
private theorem box12112_13_gram191_run0_eq : (box12112_13_gram190_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a1526532b132713251329286a285728353828632)) = box12112_13_gram191_run0 := by decide +kernel

private theorem box12112_13_gram191_run : box12112_13_gram190_left.bind (run row12112Orientation.signs 15 0xb1a5a194b563b3729172a1526532b132713251329286a285728353828632) = box12112_13_gram191_run0 :=
  box12112_13_gram191_run0_eq

def box12112_13_gram191 : Tree 12 := .close 15 0xb1a5a194b563b3729172a1526532b132713251329286a285728353828632
private theorem box12112_13_gram191_checked : box12112_13_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram190_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram191_run (by decide +kernel)

private def box12112_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram190_right.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b263726365825382a1825182b3728632813271325132))).map Grid.toRows)
private def box12112_13_gram192_run0 : Option (Grid 12) := box12112_13_gram192_run0Rows.map Grid.ofRows
private theorem box12112_13_gram192_run0_eq : (box12112_13_gram190_right.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b263726365825382a1825182b3728632813271325132)) = box12112_13_gram192_run0 := by decide +kernel

private theorem box12112_13_gram192_run : box12112_13_gram190_right.bind (run row12112Orientation.signs 15 0x21b7b1a57283b563b263726365825382a1825182b3728632813271325132) = box12112_13_gram192_run0 :=
  box12112_13_gram192_run0_eq

def box12112_13_gram192 : Tree 12 := .close 15 0x21b7b1a57283b563b263726365825382a1825182b3728632813271325132
private theorem box12112_13_gram192_checked : box12112_13_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram190_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram192_run (by decide +kernel)

def box12112_13_gram190 : Tree 12 := .split 19 0xa8b5a28576b3b873b563b263b372b5325386a8b5b8738673b563b2637263b372b832653276b3 2 8 (-125100074796427) box12112_13_gram191 box12112_13_gram192
private theorem box12112_13_gram190_checked : box12112_13_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram189_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram190_run box12112_13_gram190_left_eq box12112_13_gram190_right_eq box12112_13_gram191_checked box12112_13_gram192_checked

private def box12112_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram189_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b863b563b2637263b37286326532))).map Grid.toRows)
private def box12112_13_gram193_run0 : Option (Grid 12) := box12112_13_gram193_run0Rows.map Grid.ofRows
private theorem box12112_13_gram193_run0_eq : (box12112_13_gram189_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b863b563b2637263b37286326532)) = box12112_13_gram193_run0 := by decide +kernel

private theorem box12112_13_gram193_run : box12112_13_gram189_right.bind (run row12112Orientation.signs 21 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b863b563b2637263b37286326532) = box12112_13_gram193_run0 :=
  box12112_13_gram193_run0_eq

def box12112_13_gram193 : Tree 12 := .close 21 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a285b8738673b863b563b2637263b37286326532
private theorem box12112_13_gram193_checked : box12112_13_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram193_run (by decide +kernel)

def box12112_13_gram189 : Tree 12 := .split 18 0x76b3b263b372b263b372b263b372b263b372b276b1657683728381635382863261322130 3 6 (-21243586937877) box12112_13_gram190 box12112_13_gram193
private theorem box12112_13_gram189_checked : box12112_13_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram189_run box12112_13_gram189_left_eq box12112_13_gram189_right_eq box12112_13_gram190_checked box12112_13_gram193_checked

def box12112_13_gram187 : Tree 12 := .split 3 0x726376838652 2 3 (34875785829452) box12112_13_gram188 box12112_13_gram189
private theorem box12112_13_gram187_checked : box12112_13_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram167_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram187_run box12112_13_gram187_left_eq box12112_13_gram187_right_eq box12112_13_gram188_checked box12112_13_gram189_checked

def box12112_13_gram167 : Tree 12 := .split 4 0x5163516265326132 2 8 (-136710626180801) box12112_13_gram168 box12112_13_gram187
theorem box12112_13_gram167_checked : box12112_13_gram167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram166_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram167_run box12112_13_gram167_left_eq box12112_13_gram167_right_eq box12112_13_gram168_checked box12112_13_gram187_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
