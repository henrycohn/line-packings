module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box01.Bounds

/-! # Gram checks for row 12112 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_1_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram169_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_1_gram170_run0 : Option (Grid 12) := box12112_1_gram170_run0Rows.map Grid.ofRows
private theorem box12112_1_gram170_run0_eq : (box12112_1_gram169_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_1_gram170_run0 := by decide +kernel

private theorem box12112_1_gram170_run : box12112_1_gram169_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_1_gram170_run0 :=
  box12112_1_gram170_run0_eq

private def box12112_1_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram170_run0 0 0 3 6 (-38713102795591) false).map Grid.toRows)
private def box12112_1_gram170_left : Option (Grid 12) := box12112_1_gram170_leftRows.map Grid.ofRows
private theorem box12112_1_gram170_left_eq : splitChild? row12112Orientation.signs box12112_1_gram170_run0 0 0 3 6 (-38713102795591) false = box12112_1_gram170_left := by decide +kernel

private def box12112_1_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram170_run0 0 0 3 6 (-38713102795591) true).map Grid.toRows)
private def box12112_1_gram170_right : Option (Grid 12) := box12112_1_gram170_rightRows.map Grid.ofRows
private theorem box12112_1_gram170_right_eq : splitChild? row12112Orientation.signs box12112_1_gram170_run0 0 0 3 6 (-38713102795591) true = box12112_1_gram170_right := by decide +kernel

private def box12112_1_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram170_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
private def box12112_1_gram171_run0 : Option (Grid 12) := box12112_1_gram171_run0Rows.map Grid.ofRows
private theorem box12112_1_gram171_run0_eq : (box12112_1_gram170_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_1_gram171_run0 := by decide +kernel

private theorem box12112_1_gram171_run : box12112_1_gram170_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_1_gram171_run0 :=
  box12112_1_gram171_run0_eq

private def box12112_1_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram171_run0 0 0 2 8 (-61648127543458) false).map Grid.toRows)
private def box12112_1_gram171_left : Option (Grid 12) := box12112_1_gram171_leftRows.map Grid.ofRows
private theorem box12112_1_gram171_left_eq : splitChild? row12112Orientation.signs box12112_1_gram171_run0 0 0 2 8 (-61648127543458) false = box12112_1_gram171_left := by decide +kernel

private def box12112_1_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram171_run0 0 0 2 8 (-61648127543458) true).map Grid.toRows)
private def box12112_1_gram171_right : Option (Grid 12) := box12112_1_gram171_rightRows.map Grid.ofRows
private theorem box12112_1_gram171_right_eq : splitChild? row12112Orientation.signs box12112_1_gram171_run0 0 0 2 8 (-61648127543458) true = box12112_1_gram171_right := by decide +kernel

private theorem box12112_1_gram172_run : box12112_1_gram171_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram171_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram171_left

private def box12112_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram171_left 0 0 2 3 (47594750316273) false).map Grid.toRows)
private def box12112_1_gram172_left : Option (Grid 12) := box12112_1_gram172_leftRows.map Grid.ofRows
private theorem box12112_1_gram172_left_eq : splitChild? row12112Orientation.signs box12112_1_gram171_left 0 0 2 3 (47594750316273) false = box12112_1_gram172_left := by decide +kernel

private def box12112_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram171_left 0 0 2 3 (47594750316273) true).map Grid.toRows)
private def box12112_1_gram172_right : Option (Grid 12) := box12112_1_gram172_rightRows.map Grid.ofRows
private theorem box12112_1_gram172_right_eq : splitChild? row12112Orientation.signs box12112_1_gram171_left 0 0 2 3 (47594750316273) true = box12112_1_gram172_right := by decide +kernel

private def box12112_1_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram172_left.bind (run row12112Orientation.signs 3 0x728386526532))).map Grid.toRows)
private def box12112_1_gram173_run0 : Option (Grid 12) := box12112_1_gram173_run0Rows.map Grid.ofRows
private theorem box12112_1_gram173_run0_eq : (box12112_1_gram172_left.bind (run row12112Orientation.signs 3 0x728386526532)) = box12112_1_gram173_run0 := by decide +kernel

private theorem box12112_1_gram173_run : box12112_1_gram172_left.bind (run row12112Orientation.signs 3 0x728386526532) = box12112_1_gram173_run0 :=
  box12112_1_gram173_run0_eq

private def box12112_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram173_run0 0 0 3 6 (-63000144979695) false).map Grid.toRows)
private def box12112_1_gram173_left : Option (Grid 12) := box12112_1_gram173_leftRows.map Grid.ofRows
private theorem box12112_1_gram173_left_eq : splitChild? row12112Orientation.signs box12112_1_gram173_run0 0 0 3 6 (-63000144979695) false = box12112_1_gram173_left := by decide +kernel

private def box12112_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram173_run0 0 0 3 6 (-63000144979695) true).map Grid.toRows)
private def box12112_1_gram173_right : Option (Grid 12) := box12112_1_gram173_rightRows.map Grid.ofRows
private theorem box12112_1_gram173_right_eq : splitChild? row12112Orientation.signs box12112_1_gram173_run0 0 0 3 6 (-63000144979695) true = box12112_1_gram173_right := by decide +kernel

private def box12112_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram173_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_1_gram174_run0 : Option (Grid 12) := box12112_1_gram174_run0Rows.map Grid.ofRows
private theorem box12112_1_gram174_run0_eq : (box12112_1_gram173_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_1_gram174_run0 := by decide +kernel

private theorem box12112_1_gram174_run : box12112_1_gram173_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_1_gram174_run0 :=
  box12112_1_gram174_run0_eq

private def box12112_1_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram174_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram174_left : Option (Grid 12) := box12112_1_gram174_leftRows.map Grid.ofRows
private theorem box12112_1_gram174_left_eq : splitChild? row12112Orientation.signs box12112_1_gram174_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram174_left := by decide +kernel

private def box12112_1_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram174_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram174_right : Option (Grid 12) := box12112_1_gram174_rightRows.map Grid.ofRows
private theorem box12112_1_gram174_right_eq : splitChild? row12112Orientation.signs box12112_1_gram174_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram174_right := by decide +kernel

private def box12112_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram174_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_1_gram175_run0 : Option (Grid 12) := box12112_1_gram175_run0Rows.map Grid.ofRows
private theorem box12112_1_gram175_run0_eq : (box12112_1_gram174_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_1_gram175_run0 := by decide +kernel

private theorem box12112_1_gram175_run : box12112_1_gram174_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_1_gram175_run0 :=
  box12112_1_gram175_run0_eq

private def box12112_1_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram175_run0 0 0 2 3 (30869907012867) false).map Grid.toRows)
private def box12112_1_gram175_left : Option (Grid 12) := box12112_1_gram175_leftRows.map Grid.ofRows
private theorem box12112_1_gram175_left_eq : splitChild? row12112Orientation.signs box12112_1_gram175_run0 0 0 2 3 (30869907012867) false = box12112_1_gram175_left := by decide +kernel

private def box12112_1_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram175_run0 0 0 2 3 (30869907012867) true).map Grid.toRows)
private def box12112_1_gram175_right : Option (Grid 12) := box12112_1_gram175_rightRows.map Grid.ofRows
private theorem box12112_1_gram175_right_eq : splitChild? row12112Orientation.signs box12112_1_gram175_run0 0 0 2 3 (30869907012867) true = box12112_1_gram175_right := by decide +kernel

private def box12112_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram175_left.bind (run row12112Orientation.signs 23 0x9286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130))).map Grid.toRows)
private def box12112_1_gram176_run0 : Option (Grid 12) := box12112_1_gram176_run0Rows.map Grid.ofRows
private theorem box12112_1_gram176_run0_eq : (box12112_1_gram175_left.bind (run row12112Orientation.signs 23 0x9286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130)) = box12112_1_gram176_run0 := by decide +kernel

private theorem box12112_1_gram176_run : box12112_1_gram175_left.bind (run row12112Orientation.signs 23 0x9286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130) = box12112_1_gram176_run0 :=
  box12112_1_gram176_run0_eq

def box12112_1_gram176 : Tree 12 := .close 23 0x9286927686b376b3b873b387b873b832b387b27676b39283b873b3729362b832b376b27676837283863292712130
private theorem box12112_1_gram176_checked : box12112_1_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram175_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram176_run (by decide +kernel)

private def box12112_1_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram175_right.bind (run row12112Orientation.signs 26 0x86418431862143214310429661946452423140314381425154969563538291825182936251628632653281326132513292712130))).map Grid.toRows)
private def box12112_1_gram177_run0 : Option (Grid 12) := box12112_1_gram177_run0Rows.map Grid.ofRows
private theorem box12112_1_gram177_run0_eq : (box12112_1_gram175_right.bind (run row12112Orientation.signs 26 0x86418431862143214310429661946452423140314381425154969563538291825182936251628632653281326132513292712130)) = box12112_1_gram177_run0 := by decide +kernel

private theorem box12112_1_gram177_run : box12112_1_gram175_right.bind (run row12112Orientation.signs 26 0x86418431862143214310429661946452423140314381425154969563538291825182936251628632653281326132513292712130) = box12112_1_gram177_run0 :=
  box12112_1_gram177_run0_eq

def box12112_1_gram177 : Tree 12 := .close 26 0x86418431862143214310429661946452423140314381425154969563538291825182936251628632653281326132513292712130
private theorem box12112_1_gram177_checked : box12112_1_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram175_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram177_run (by decide +kernel)

def box12112_1_gram175 : Tree 12 := .split 1 0x7283 2 3 (30869907012867) box12112_1_gram176 box12112_1_gram177
private theorem box12112_1_gram175_checked : box12112_1_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram174_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram175_run box12112_1_gram175_left_eq box12112_1_gram175_right_eq box12112_1_gram176_checked box12112_1_gram177_checked

private def box12112_1_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram174_right.bind (run row12112Orientation.signs 9 0x63b77683863263b77683863263b776838632))).map Grid.toRows)
private def box12112_1_gram178_run0 : Option (Grid 12) := box12112_1_gram178_run0Rows.map Grid.ofRows
private theorem box12112_1_gram178_run0_eq : (box12112_1_gram174_right.bind (run row12112Orientation.signs 9 0x63b77683863263b77683863263b776838632)) = box12112_1_gram178_run0 := by decide +kernel

private theorem box12112_1_gram178_run : box12112_1_gram174_right.bind (run row12112Orientation.signs 9 0x63b77683863263b77683863263b776838632) = box12112_1_gram178_run0 :=
  box12112_1_gram178_run0_eq

def box12112_1_gram178 : Tree 12 := .close 9 0x63b77683863263b77683863263b776838632
private theorem box12112_1_gram178_checked : box12112_1_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram174_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram178_run (by decide +kernel)

def box12112_1_gram174 : Tree 12 := .split 3 0x6130b2636032 2 8 (-85399659460456) box12112_1_gram175 box12112_1_gram178
private theorem box12112_1_gram174_checked : box12112_1_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram173_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram174_run box12112_1_gram174_left_eq box12112_1_gram174_right_eq box12112_1_gram175_checked box12112_1_gram178_checked

private def box12112_1_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram173_right.bind (run row12112Orientation.signs 11 0x92639283b87393629286b376b2767683863286526532))).map Grid.toRows)
private def box12112_1_gram179_run0 : Option (Grid 12) := box12112_1_gram179_run0Rows.map Grid.ofRows
private theorem box12112_1_gram179_run0_eq : (box12112_1_gram173_right.bind (run row12112Orientation.signs 11 0x92639283b87393629286b376b2767683863286526532)) = box12112_1_gram179_run0 := by decide +kernel

private theorem box12112_1_gram179_run : box12112_1_gram173_right.bind (run row12112Orientation.signs 11 0x92639283b87393629286b376b2767683863286526532) = box12112_1_gram179_run0 :=
  box12112_1_gram179_run0_eq

private def box12112_1_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram179_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram179_left : Option (Grid 12) := box12112_1_gram179_leftRows.map Grid.ofRows
private theorem box12112_1_gram179_left_eq : splitChild? row12112Orientation.signs box12112_1_gram179_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram179_left := by decide +kernel

private def box12112_1_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram179_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram179_right : Option (Grid 12) := box12112_1_gram179_rightRows.map Grid.ofRows
private theorem box12112_1_gram179_right_eq : splitChild? row12112Orientation.signs box12112_1_gram179_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram179_right := by decide +kernel

private def box12112_1_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram179_left.bind (run row12112Orientation.signs 24 0xb287829672969286927686b376b3b873b263b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283))).map Grid.toRows)
private def box12112_1_gram180_run0 : Option (Grid 12) := box12112_1_gram180_run0Rows.map Grid.ofRows
private theorem box12112_1_gram180_run0_eq : (box12112_1_gram179_left.bind (run row12112Orientation.signs 24 0xb287829672969286927686b376b3b873b263b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283)) = box12112_1_gram180_run0 := by decide +kernel

private theorem box12112_1_gram180_run : box12112_1_gram179_left.bind (run row12112Orientation.signs 24 0xb287829672969286927686b376b3b873b263b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283) = box12112_1_gram180_run0 :=
  box12112_1_gram180_run0_eq

def box12112_1_gram180 : Tree 12 := .close 24 0xb287829672969286927686b376b3b873b263b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283
private theorem box12112_1_gram180_checked : box12112_1_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram179_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram180_run (by decide +kernel)

private def box12112_1_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram179_right.bind (run row12112Orientation.signs 11 0x32b6b37676b37683b27363b7b38776837283b8328632))).map Grid.toRows)
private def box12112_1_gram181_run0 : Option (Grid 12) := box12112_1_gram181_run0Rows.map Grid.ofRows
private theorem box12112_1_gram181_run0_eq : (box12112_1_gram179_right.bind (run row12112Orientation.signs 11 0x32b6b37676b37683b27363b7b38776837283b8328632)) = box12112_1_gram181_run0 := by decide +kernel

private theorem box12112_1_gram181_run : box12112_1_gram179_right.bind (run row12112Orientation.signs 11 0x32b6b37676b37683b27363b7b38776837283b8328632) = box12112_1_gram181_run0 :=
  box12112_1_gram181_run0_eq

def box12112_1_gram181 : Tree 12 := .close 11 0x32b6b37676b37683b27363b7b38776837283b8328632
private theorem box12112_1_gram181_checked : box12112_1_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram179_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram181_run (by decide +kernel)

def box12112_1_gram179 : Tree 12 := .split 11 0x92639283b87393629286b376b2767683863286526532 2 8 (-85399659460456) box12112_1_gram180 box12112_1_gram181
private theorem box12112_1_gram179_checked : box12112_1_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram173_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram179_run box12112_1_gram179_left_eq box12112_1_gram179_right_eq box12112_1_gram180_checked box12112_1_gram181_checked

def box12112_1_gram173 : Tree 12 := .split 3 0x728386526532 3 6 (-63000144979695) box12112_1_gram174 box12112_1_gram179
private theorem box12112_1_gram173_checked : box12112_1_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram173_run box12112_1_gram173_left_eq box12112_1_gram173_right_eq box12112_1_gram174_checked box12112_1_gram179_checked

private def box12112_1_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram172_right.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_1_gram182_run0 : Option (Grid 12) := box12112_1_gram182_run0Rows.map Grid.ofRows
private theorem box12112_1_gram182_run0_eq : (box12112_1_gram172_right.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_1_gram182_run0 := by decide +kernel

private theorem box12112_1_gram182_run : box12112_1_gram172_right.bind (run row12112Orientation.signs 2 0x61306032) = box12112_1_gram182_run0 :=
  box12112_1_gram182_run0_eq

private def box12112_1_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram182_run0 0 0 3 6 (-63000144979695) false).map Grid.toRows)
private def box12112_1_gram182_left : Option (Grid 12) := box12112_1_gram182_leftRows.map Grid.ofRows
private theorem box12112_1_gram182_left_eq : splitChild? row12112Orientation.signs box12112_1_gram182_run0 0 0 3 6 (-63000144979695) false = box12112_1_gram182_left := by decide +kernel

private def box12112_1_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram182_run0 0 0 3 6 (-63000144979695) true).map Grid.toRows)
private def box12112_1_gram182_right : Option (Grid 12) := box12112_1_gram182_rightRows.map Grid.ofRows
private theorem box12112_1_gram182_right_eq : splitChild? row12112Orientation.signs box12112_1_gram182_run0 0 0 3 6 (-63000144979695) true = box12112_1_gram182_right := by decide +kernel

private def box12112_1_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram182_left.bind (run row12112Orientation.signs 3 0x726350636532))).map Grid.toRows)
private def box12112_1_gram183_run0 : Option (Grid 12) := box12112_1_gram183_run0Rows.map Grid.ofRows
private theorem box12112_1_gram183_run0_eq : (box12112_1_gram182_left.bind (run row12112Orientation.signs 3 0x726350636532)) = box12112_1_gram183_run0 := by decide +kernel

private theorem box12112_1_gram183_run : box12112_1_gram182_left.bind (run row12112Orientation.signs 3 0x726350636532) = box12112_1_gram183_run0 :=
  box12112_1_gram183_run0_eq

private def box12112_1_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram183_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram183_left : Option (Grid 12) := box12112_1_gram183_leftRows.map Grid.ofRows
private theorem box12112_1_gram183_left_eq : splitChild? row12112Orientation.signs box12112_1_gram183_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram183_left := by decide +kernel

private def box12112_1_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram183_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram183_right : Option (Grid 12) := box12112_1_gram183_rightRows.map Grid.ofRows
private theorem box12112_1_gram183_right_eq : splitChild? row12112Orientation.signs box12112_1_gram183_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram183_right := by decide +kernel

private def box12112_1_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram183_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_1_gram184_run0 : Option (Grid 12) := box12112_1_gram184_run0Rows.map Grid.ofRows
private theorem box12112_1_gram184_run0_eq : (box12112_1_gram183_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_1_gram184_run0 := by decide +kernel

private theorem box12112_1_gram184_run : box12112_1_gram183_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_1_gram184_run0 :=
  box12112_1_gram184_run0_eq

private def box12112_1_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram184_run0 0 0 2 3 (64319593619679) false).map Grid.toRows)
private def box12112_1_gram184_left : Option (Grid 12) := box12112_1_gram184_leftRows.map Grid.ofRows
private theorem box12112_1_gram184_left_eq : splitChild? row12112Orientation.signs box12112_1_gram184_run0 0 0 2 3 (64319593619679) false = box12112_1_gram184_left := by decide +kernel

private def box12112_1_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram184_run0 0 0 2 3 (64319593619679) true).map Grid.toRows)
private def box12112_1_gram184_right : Option (Grid 12) := box12112_1_gram184_rightRows.map Grid.ofRows
private theorem box12112_1_gram184_right_eq : splitChild? row12112Orientation.signs box12112_1_gram184_run0 0 0 2 3 (64319593619679) true = box12112_1_gram184_right := by decide +kernel

private def box12112_1_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram184_left.bind (run row12112Orientation.signs 18 0x928692859563958286528632659882969285956353829562936286528632653292712130))).map Grid.toRows)
private def box12112_1_gram185_run0 : Option (Grid 12) := box12112_1_gram185_run0Rows.map Grid.ofRows
private theorem box12112_1_gram185_run0_eq : (box12112_1_gram184_left.bind (run row12112Orientation.signs 18 0x928692859563958286528632659882969285956353829562936286528632653292712130)) = box12112_1_gram185_run0 := by decide +kernel

private theorem box12112_1_gram185_run : box12112_1_gram184_left.bind (run row12112Orientation.signs 18 0x928692859563958286528632659882969285956353829562936286528632653292712130) = box12112_1_gram185_run0 :=
  box12112_1_gram185_run0_eq

def box12112_1_gram185 : Tree 12 := .close 18 0x928692859563958286528632659882969285956353829562936286528632653292712130
private theorem box12112_1_gram185_checked : box12112_1_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram185_run (by decide +kernel)

private def box12112_1_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram184_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130))).map Grid.toRows)
private def box12112_1_gram186_run0 : Option (Grid 12) := box12112_1_gram186_run0Rows.map Grid.ofRows
private theorem box12112_1_gram186_run0_eq : (box12112_1_gram184_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130)) = box12112_1_gram186_run0 := by decide +kernel

private theorem box12112_1_gram186_run : box12112_1_gram184_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130) = box12112_1_gram186_run0 :=
  box12112_1_gram186_run0_eq

def box12112_1_gram186 : Tree 12 := .close 8 0x82969285956395628632653292712130
private theorem box12112_1_gram186_checked : box12112_1_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram184_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram186_run (by decide +kernel)

def box12112_1_gram184 : Tree 12 := .split 1 0x7283 2 3 (64319593619679) box12112_1_gram185 box12112_1_gram186
private theorem box12112_1_gram184_checked : box12112_1_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram183_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram184_run box12112_1_gram184_left_eq box12112_1_gram184_right_eq box12112_1_gram185_checked box12112_1_gram186_checked

private def box12112_1_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram183_right.bind (run row12112Orientation.signs 3 0x512042857283))).map Grid.toRows)
private def box12112_1_gram187_run0 : Option (Grid 12) := box12112_1_gram187_run0Rows.map Grid.ofRows
private theorem box12112_1_gram187_run0_eq : (box12112_1_gram183_right.bind (run row12112Orientation.signs 3 0x512042857283)) = box12112_1_gram187_run0 := by decide +kernel

private theorem box12112_1_gram187_run : box12112_1_gram183_right.bind (run row12112Orientation.signs 3 0x512042857283) = box12112_1_gram187_run0 :=
  box12112_1_gram187_run0_eq

private def box12112_1_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram187_run0 0 0 2 3 (64319593619679) false).map Grid.toRows)
private def box12112_1_gram187_left : Option (Grid 12) := box12112_1_gram187_leftRows.map Grid.ofRows
private theorem box12112_1_gram187_left_eq : splitChild? row12112Orientation.signs box12112_1_gram187_run0 0 0 2 3 (64319593619679) false = box12112_1_gram187_left := by decide +kernel

private def box12112_1_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram187_run0 0 0 2 3 (64319593619679) true).map Grid.toRows)
private def box12112_1_gram187_right : Option (Grid 12) := box12112_1_gram187_rightRows.map Grid.ofRows
private theorem box12112_1_gram187_right_eq : splitChild? row12112Orientation.signs box12112_1_gram187_run0 0 0 2 3 (64319593619679) true = box12112_1_gram187_right := by decide +kernel

private def box12112_1_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram187_left.bind (run row12112Orientation.signs 14 0x84314321846043104210403186324381865265328132803260322130))).map Grid.toRows)
private def box12112_1_gram188_run0 : Option (Grid 12) := box12112_1_gram188_run0Rows.map Grid.ofRows
private theorem box12112_1_gram188_run0_eq : (box12112_1_gram187_left.bind (run row12112Orientation.signs 14 0x84314321846043104210403186324381865265328132803260322130)) = box12112_1_gram188_run0 := by decide +kernel

private theorem box12112_1_gram188_run : box12112_1_gram187_left.bind (run row12112Orientation.signs 14 0x84314321846043104210403186324381865265328132803260322130) = box12112_1_gram188_run0 :=
  box12112_1_gram188_run0_eq

def box12112_1_gram188 : Tree 12 := .close 14 0x84314321846043104210403186324381865265328132803260322130
private theorem box12112_1_gram188_checked : box12112_1_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram188_run (by decide +kernel)

private def box12112_1_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram187_right.bind (run row12112Orientation.signs 32 0x6194648084a9a9859563958265829382a8218690a18290629071a251a821a1949182936292868632865265327032a251902192837283718353829182518293628132613251328032603292712130))).map Grid.toRows)
private def box12112_1_gram189_run0 : Option (Grid 12) := box12112_1_gram189_run0Rows.map Grid.ofRows
private theorem box12112_1_gram189_run0_eq : (box12112_1_gram187_right.bind (run row12112Orientation.signs 32 0x6194648084a9a9859563958265829382a8218690a18290629071a251a821a1949182936292868632865265327032a251902192837283718353829182518293628132613251328032603292712130)) = box12112_1_gram189_run0 := by decide +kernel

private def box12112_1_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram189_run0.bind (run row12112Orientation.signs 7 0x6194648084a9a985956395826582))).map Grid.toRows)
private def box12112_1_gram189_run32 : Option (Grid 12) := box12112_1_gram189_run32Rows.map Grid.ofRows
private theorem box12112_1_gram189_run32_eq : (box12112_1_gram189_run0.bind (run row12112Orientation.signs 7 0x6194648084a9a985956395826582)) = box12112_1_gram189_run32 := by decide +kernel

private theorem box12112_1_gram189_run : box12112_1_gram187_right.bind (run row12112Orientation.signs 39 0x6194648084a9a9859563958265829382a8218690a18290629071a251a821a1949182936292868632865265327032a251902192837283718353829182518293628132613251328032603292712130) = box12112_1_gram189_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x6194648084a9a9859563958265829382a8218690a18290629071a251a821a1949182936292868632865265327032a251902192837283718353829182518293628132613251328032603292712130 box12112_1_gram189_run0_eq (box12112_1_gram189_run32_eq)

def box12112_1_gram189 : Tree 12 := .close 39 0x6194648084a9a9859563958265829382a8218690a18290629071a251a821a1949182936292868632865265327032a251902192837283718353829182518293628132613251328032603292712130
private theorem box12112_1_gram189_checked : box12112_1_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram187_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram189_run (by decide +kernel)

def box12112_1_gram187 : Tree 12 := .split 3 0x512042857283 2 3 (64319593619679) box12112_1_gram188 box12112_1_gram189
private theorem box12112_1_gram187_checked : box12112_1_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram183_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram187_run box12112_1_gram187_left_eq box12112_1_gram187_right_eq box12112_1_gram188_checked box12112_1_gram189_checked

def box12112_1_gram183 : Tree 12 := .split 3 0x726350636532 2 8 (-85399659460456) box12112_1_gram184 box12112_1_gram187
private theorem box12112_1_gram183_checked : box12112_1_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram182_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram183_run box12112_1_gram183_left_eq box12112_1_gram183_right_eq box12112_1_gram184_checked box12112_1_gram187_checked

private def box12112_1_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram182_right.bind (run row12112Orientation.signs 2 0x72636532))).map Grid.toRows)
private def box12112_1_gram190_run0 : Option (Grid 12) := box12112_1_gram190_run0Rows.map Grid.ofRows
private theorem box12112_1_gram190_run0_eq : (box12112_1_gram182_right.bind (run row12112Orientation.signs 2 0x72636532)) = box12112_1_gram190_run0 := by decide +kernel

private theorem box12112_1_gram190_run : box12112_1_gram182_right.bind (run row12112Orientation.signs 2 0x72636532) = box12112_1_gram190_run0 :=
  box12112_1_gram190_run0_eq

private def box12112_1_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram190_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram190_left : Option (Grid 12) := box12112_1_gram190_leftRows.map Grid.ofRows
private theorem box12112_1_gram190_left_eq : splitChild? row12112Orientation.signs box12112_1_gram190_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram190_left := by decide +kernel

private def box12112_1_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram190_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram190_right : Option (Grid 12) := box12112_1_gram190_rightRows.map Grid.ofRows
private theorem box12112_1_gram190_right_eq : splitChild? row12112Orientation.signs box12112_1_gram190_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram190_right := by decide +kernel

private def box12112_1_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram190_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_1_gram191_run0 : Option (Grid 12) := box12112_1_gram191_run0Rows.map Grid.ofRows
private theorem box12112_1_gram191_run0_eq : (box12112_1_gram190_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_1_gram191_run0 := by decide +kernel

private theorem box12112_1_gram191_run : box12112_1_gram190_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_1_gram191_run0 :=
  box12112_1_gram191_run0_eq

private def box12112_1_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram191_run0 0 0 2 3 (64319593619679) false).map Grid.toRows)
private def box12112_1_gram191_left : Option (Grid 12) := box12112_1_gram191_leftRows.map Grid.ofRows
private theorem box12112_1_gram191_left_eq : splitChild? row12112Orientation.signs box12112_1_gram191_run0 0 0 2 3 (64319593619679) false = box12112_1_gram191_left := by decide +kernel

private def box12112_1_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram191_run0 0 0 2 3 (64319593619679) true).map Grid.toRows)
private def box12112_1_gram191_right : Option (Grid 12) := box12112_1_gram191_rightRows.map Grid.ofRows
private theorem box12112_1_gram191_right_eq : splitChild? row12112Orientation.signs box12112_1_gram191_run0 0 0 2 3 (64319593619679) true = box12112_1_gram191_right := by decide +kernel

private def box12112_1_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram191_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276768386327283918286526532813292712130))).map Grid.toRows)
private def box12112_1_gram192_run0 : Option (Grid 12) := box12112_1_gram192_run0Rows.map Grid.ofRows
private theorem box12112_1_gram192_run0_eq : (box12112_1_gram191_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276768386327283918286526532813292712130)) = box12112_1_gram192_run0 := by decide +kernel

private theorem box12112_1_gram192_run : box12112_1_gram191_left.bind (run row12112Orientation.signs 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276768386327283918286526532813292712130) = box12112_1_gram192_run0 :=
  box12112_1_gram192_run0_eq

private def box12112_1_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram192_run0 0 0 3 6 (-50856623887643) false).map Grid.toRows)
private def box12112_1_gram192_left : Option (Grid 12) := box12112_1_gram192_leftRows.map Grid.ofRows
private theorem box12112_1_gram192_left_eq : splitChild? row12112Orientation.signs box12112_1_gram192_run0 0 0 3 6 (-50856623887643) false = box12112_1_gram192_left := by decide +kernel

private def box12112_1_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram192_run0 0 0 3 6 (-50856623887643) true).map Grid.toRows)
private def box12112_1_gram192_right : Option (Grid 12) := box12112_1_gram192_rightRows.map Grid.ofRows
private theorem box12112_1_gram192_right_eq : splitChild? row12112Orientation.signs box12112_1_gram192_run0 0 0 3 6 (-50856623887643) true = box12112_1_gram192_right := by decide +kernel

private def box12112_1_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram192_left.bind (run row12112Orientation.signs 19 0x829692869276728386328296927676b3b387b873b863b3877683b873b8639263b37293628632))).map Grid.toRows)
private def box12112_1_gram193_run0 : Option (Grid 12) := box12112_1_gram193_run0Rows.map Grid.ofRows
private theorem box12112_1_gram193_run0_eq : (box12112_1_gram192_left.bind (run row12112Orientation.signs 19 0x829692869276728386328296927676b3b387b873b863b3877683b873b8639263b37293628632)) = box12112_1_gram193_run0 := by decide +kernel

private theorem box12112_1_gram193_run : box12112_1_gram192_left.bind (run row12112Orientation.signs 19 0x829692869276728386328296927676b3b387b873b863b3877683b873b8639263b37293628632) = box12112_1_gram193_run0 :=
  box12112_1_gram193_run0_eq

def box12112_1_gram193 : Tree 12 := .close 19 0x829692869276728386328296927676b3b387b873b863b3877683b873b8639263b37293628632
private theorem box12112_1_gram193_checked : box12112_1_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram193_run (by decide +kernel)

private def box12112_1_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram192_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032))).map Grid.toRows)
private def box12112_1_gram194_run0 : Option (Grid 12) := box12112_1_gram194_run0Rows.map Grid.ofRows
private theorem box12112_1_gram194_run0_eq : (box12112_1_gram192_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032)) = box12112_1_gram194_run0 := by decide +kernel

private theorem box12112_1_gram194_run : box12112_1_gram192_right.bind (run row12112Orientation.signs 9 0x619491848461619464808063863261326032) = box12112_1_gram194_run0 :=
  box12112_1_gram194_run0_eq

def box12112_1_gram194 : Tree 12 := .close 9 0x619491848461619464808063863261326032
private theorem box12112_1_gram194_checked : box12112_1_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram194_run (by decide +kernel)

def box12112_1_gram192 : Tree 12 := .split 29 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b276768386327283918286526532813292712130 3 6 (-50856623887643) box12112_1_gram193 box12112_1_gram194
private theorem box12112_1_gram192_checked : box12112_1_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram191_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram192_run box12112_1_gram192_left_eq box12112_1_gram192_right_eq box12112_1_gram193_checked box12112_1_gram194_checked

private def box12112_1_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram191_right.bind (run row12112Orientation.signs 9 0x907170329021728391828132803292712130))).map Grid.toRows)
private def box12112_1_gram195_run0 : Option (Grid 12) := box12112_1_gram195_run0Rows.map Grid.ofRows
private theorem box12112_1_gram195_run0_eq : (box12112_1_gram191_right.bind (run row12112Orientation.signs 9 0x907170329021728391828132803292712130)) = box12112_1_gram195_run0 := by decide +kernel

private theorem box12112_1_gram195_run : box12112_1_gram191_right.bind (run row12112Orientation.signs 9 0x907170329021728391828132803292712130) = box12112_1_gram195_run0 :=
  box12112_1_gram195_run0_eq

private def box12112_1_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram195_run0 0 0 3 6 (-50856623887643) false).map Grid.toRows)
private def box12112_1_gram195_left : Option (Grid 12) := box12112_1_gram195_leftRows.map Grid.ofRows
private theorem box12112_1_gram195_left_eq : splitChild? row12112Orientation.signs box12112_1_gram195_run0 0 0 3 6 (-50856623887643) false = box12112_1_gram195_left := by decide +kernel

private def box12112_1_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram195_run0 0 0 3 6 (-50856623887643) true).map Grid.toRows)
private def box12112_1_gram195_right : Option (Grid 12) := box12112_1_gram195_rightRows.map Grid.ofRows
private theorem box12112_1_gram195_right_eq : splitChild? row12112Orientation.signs box12112_1_gram195_run0 0 0 3 6 (-50856623887643) true = box12112_1_gram195_right := by decide +kernel

private def box12112_1_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram195_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_1_gram196_run0 : Option (Grid 12) := box12112_1_gram196_run0Rows.map Grid.ofRows
private theorem box12112_1_gram196_run0_eq : (box12112_1_gram195_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_1_gram196_run0 := by decide +kernel

private theorem box12112_1_gram196_run : box12112_1_gram195_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_1_gram196_run0 :=
  box12112_1_gram196_run0_eq

def box12112_1_gram196 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_1_gram196_checked : box12112_1_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram195_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram196_run (by decide +kernel)

private def box12112_1_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram195_right.bind (run row12112Orientation.signs 11 0x63106194648080638690907393628652653261326032))).map Grid.toRows)
private def box12112_1_gram197_run0 : Option (Grid 12) := box12112_1_gram197_run0Rows.map Grid.ofRows
private theorem box12112_1_gram197_run0_eq : (box12112_1_gram195_right.bind (run row12112Orientation.signs 11 0x63106194648080638690907393628652653261326032)) = box12112_1_gram197_run0 := by decide +kernel

private theorem box12112_1_gram197_run : box12112_1_gram195_right.bind (run row12112Orientation.signs 11 0x63106194648080638690907393628652653261326032) = box12112_1_gram197_run0 :=
  box12112_1_gram197_run0_eq

def box12112_1_gram197 : Tree 12 := .close 11 0x63106194648080638690907393628652653261326032
private theorem box12112_1_gram197_checked : box12112_1_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram197_run (by decide +kernel)

def box12112_1_gram195 : Tree 12 := .split 9 0x907170329021728391828132803292712130 3 6 (-50856623887643) box12112_1_gram196 box12112_1_gram197
private theorem box12112_1_gram195_checked : box12112_1_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram191_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram195_run box12112_1_gram195_left_eq box12112_1_gram195_right_eq box12112_1_gram196_checked box12112_1_gram197_checked

def box12112_1_gram191 : Tree 12 := .split 1 0x7283 2 3 (64319593619679) box12112_1_gram192 box12112_1_gram195
private theorem box12112_1_gram191_checked : box12112_1_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram190_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram191_run box12112_1_gram191_left_eq box12112_1_gram191_right_eq box12112_1_gram192_checked box12112_1_gram195_checked

private def box12112_1_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram190_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_1_gram198_run0 : Option (Grid 12) := box12112_1_gram198_run0Rows.map Grid.ofRows
private theorem box12112_1_gram198_run0_eq : (box12112_1_gram190_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_1_gram198_run0 := by decide +kernel

private theorem box12112_1_gram198_run : box12112_1_gram190_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_1_gram198_run0 :=
  box12112_1_gram198_run0_eq

private def box12112_1_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram198_run0 0 0 2 3 (64319593619679) false).map Grid.toRows)
private def box12112_1_gram198_left : Option (Grid 12) := box12112_1_gram198_leftRows.map Grid.ofRows
private theorem box12112_1_gram198_left_eq : splitChild? row12112Orientation.signs box12112_1_gram198_run0 0 0 2 3 (64319593619679) false = box12112_1_gram198_left := by decide +kernel

private def box12112_1_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram198_run0 0 0 2 3 (64319593619679) true).map Grid.toRows)
private def box12112_1_gram198_right : Option (Grid 12) := box12112_1_gram198_rightRows.map Grid.ofRows
private theorem box12112_1_gram198_right_eq : splitChild? row12112Orientation.signs box12112_1_gram198_run0 0 0 2 3 (64319593619679) true = box12112_1_gram198_right := by decide +kernel

private def box12112_1_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram198_left.bind (run row12112Orientation.signs 11 0x61949184846161946480918286328132613260322130))).map Grid.toRows)
private def box12112_1_gram199_run0 : Option (Grid 12) := box12112_1_gram199_run0Rows.map Grid.ofRows
private theorem box12112_1_gram199_run0_eq : (box12112_1_gram198_left.bind (run row12112Orientation.signs 11 0x61949184846161946480918286328132613260322130)) = box12112_1_gram199_run0 := by decide +kernel

private theorem box12112_1_gram199_run : box12112_1_gram198_left.bind (run row12112Orientation.signs 11 0x61949184846161946480918286328132613260322130) = box12112_1_gram199_run0 :=
  box12112_1_gram199_run0_eq

def box12112_1_gram199 : Tree 12 := .close 11 0x61949184846161946480918286328132613260322130
private theorem box12112_1_gram199_checked : box12112_1_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram198_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram199_run (by decide +kernel)

private def box12112_1_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram198_right.bind (run row12112Orientation.signs 10 0x6321619464806130918286328132803260322130))).map Grid.toRows)
private def box12112_1_gram200_run0 : Option (Grid 12) := box12112_1_gram200_run0Rows.map Grid.ofRows
private theorem box12112_1_gram200_run0_eq : (box12112_1_gram198_right.bind (run row12112Orientation.signs 10 0x6321619464806130918286328132803260322130)) = box12112_1_gram200_run0 := by decide +kernel

private theorem box12112_1_gram200_run : box12112_1_gram198_right.bind (run row12112Orientation.signs 10 0x6321619464806130918286328132803260322130) = box12112_1_gram200_run0 :=
  box12112_1_gram200_run0_eq

def box12112_1_gram200 : Tree 12 := .close 10 0x6321619464806130918286328132803260322130
private theorem box12112_1_gram200_checked : box12112_1_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram200_run (by decide +kernel)

def box12112_1_gram198 : Tree 12 := .split 1 0x8652 2 3 (64319593619679) box12112_1_gram199 box12112_1_gram200
private theorem box12112_1_gram198_checked : box12112_1_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram190_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram198_run box12112_1_gram198_left_eq box12112_1_gram198_right_eq box12112_1_gram199_checked box12112_1_gram200_checked

def box12112_1_gram190 : Tree 12 := .split 2 0x72636532 2 8 (-85399659460456) box12112_1_gram191 box12112_1_gram198
private theorem box12112_1_gram190_checked : box12112_1_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram190_run box12112_1_gram190_left_eq box12112_1_gram190_right_eq box12112_1_gram191_checked box12112_1_gram198_checked

def box12112_1_gram182 : Tree 12 := .split 2 0x61306032 3 6 (-63000144979695) box12112_1_gram183 box12112_1_gram190
private theorem box12112_1_gram182_checked : box12112_1_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram172_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram182_run box12112_1_gram182_left_eq box12112_1_gram182_right_eq box12112_1_gram183_checked box12112_1_gram190_checked

def box12112_1_gram172 : Tree 12 := .split 0 0x0 2 3 (47594750316273) box12112_1_gram173 box12112_1_gram182
private theorem box12112_1_gram172_checked : box12112_1_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram172_run box12112_1_gram172_left_eq box12112_1_gram172_right_eq box12112_1_gram173_checked box12112_1_gram182_checked

private def box12112_1_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram171_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_1_gram201_run0 : Option (Grid 12) := box12112_1_gram201_run0Rows.map Grid.ofRows
private theorem box12112_1_gram201_run0_eq : (box12112_1_gram171_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_1_gram201_run0 := by decide +kernel

private theorem box12112_1_gram201_run : box12112_1_gram171_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_1_gram201_run0 :=
  box12112_1_gram201_run0_eq

private def box12112_1_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram201_run0 0 0 2 3 (47594750316273) false).map Grid.toRows)
private def box12112_1_gram201_left : Option (Grid 12) := box12112_1_gram201_leftRows.map Grid.ofRows
private theorem box12112_1_gram201_left_eq : splitChild? row12112Orientation.signs box12112_1_gram201_run0 0 0 2 3 (47594750316273) false = box12112_1_gram201_left := by decide +kernel

private def box12112_1_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram201_run0 0 0 2 3 (47594750316273) true).map Grid.toRows)
private def box12112_1_gram201_right : Option (Grid 12) := box12112_1_gram201_rightRows.map Grid.ofRows
private theorem box12112_1_gram201_right_eq : splitChild? row12112Orientation.signs box12112_1_gram201_run0 0 0 2 3 (47594750316273) true = box12112_1_gram201_right := by decide +kernel

private def box12112_1_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram201_left.bind (run row12112Orientation.signs 16 0x8041403184212180429892838073936281327032438192712180728381322130))).map Grid.toRows)
private def box12112_1_gram202_run0 : Option (Grid 12) := box12112_1_gram202_run0Rows.map Grid.ofRows
private theorem box12112_1_gram202_run0_eq : (box12112_1_gram201_left.bind (run row12112Orientation.signs 16 0x8041403184212180429892838073936281327032438192712180728381322130)) = box12112_1_gram202_run0 := by decide +kernel

private theorem box12112_1_gram202_run : box12112_1_gram201_left.bind (run row12112Orientation.signs 16 0x8041403184212180429892838073936281327032438192712180728381322130) = box12112_1_gram202_run0 :=
  box12112_1_gram202_run0_eq

def box12112_1_gram202 : Tree 12 := .close 16 0x8041403184212180429892838073936281327032438192712180728381322130
private theorem box12112_1_gram202_checked : box12112_1_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram201_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram202_run (by decide +kernel)

private def box12112_1_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram201_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_1_gram203_run0 : Option (Grid 12) := box12112_1_gram203_run0Rows.map Grid.ofRows
private theorem box12112_1_gram203_run0_eq : (box12112_1_gram201_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_1_gram203_run0 := by decide +kernel

private theorem box12112_1_gram203_run : box12112_1_gram201_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_1_gram203_run0 :=
  box12112_1_gram203_run0_eq

def box12112_1_gram203 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_1_gram203_checked : box12112_1_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram201_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram203_run (by decide +kernel)

def box12112_1_gram201 : Tree 12 := .split 1 0x4285 2 3 (47594750316273) box12112_1_gram202 box12112_1_gram203
private theorem box12112_1_gram201_checked : box12112_1_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram201_run box12112_1_gram201_left_eq box12112_1_gram201_right_eq box12112_1_gram202_checked box12112_1_gram203_checked

def box12112_1_gram171 : Tree 12 := .split 2 0xb2637263 2 8 (-61648127543458) box12112_1_gram172 box12112_1_gram201
private theorem box12112_1_gram171_checked : box12112_1_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram171_run box12112_1_gram171_left_eq box12112_1_gram171_right_eq box12112_1_gram172_checked box12112_1_gram201_checked

private def box12112_1_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram170_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_1_gram204_run0 : Option (Grid 12) := box12112_1_gram204_run0Rows.map Grid.ofRows
private theorem box12112_1_gram204_run0_eq : (box12112_1_gram170_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_1_gram204_run0 := by decide +kernel

private theorem box12112_1_gram204_run : box12112_1_gram170_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_1_gram204_run0 :=
  box12112_1_gram204_run0_eq

private def box12112_1_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram204_run0 0 0 2 8 (-61648127543458) false).map Grid.toRows)
private def box12112_1_gram204_left : Option (Grid 12) := box12112_1_gram204_leftRows.map Grid.ofRows
private theorem box12112_1_gram204_left_eq : splitChild? row12112Orientation.signs box12112_1_gram204_run0 0 0 2 8 (-61648127543458) false = box12112_1_gram204_left := by decide +kernel

private def box12112_1_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram204_run0 0 0 2 8 (-61648127543458) true).map Grid.toRows)
private def box12112_1_gram204_right : Option (Grid 12) := box12112_1_gram204_rightRows.map Grid.ofRows
private theorem box12112_1_gram204_right_eq : splitChild? row12112Orientation.signs box12112_1_gram204_run0 0 0 2 8 (-61648127543458) true = box12112_1_gram204_right := by decide +kernel

private def box12112_1_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram204_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_1_gram205_run0 : Option (Grid 12) := box12112_1_gram205_run0Rows.map Grid.ofRows
private theorem box12112_1_gram205_run0_eq : (box12112_1_gram204_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_1_gram205_run0 := by decide +kernel

private theorem box12112_1_gram205_run : box12112_1_gram204_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_1_gram205_run0 :=
  box12112_1_gram205_run0_eq

private def box12112_1_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram205_run0 0 0 2 3 (47594750316273) false).map Grid.toRows)
private def box12112_1_gram205_left : Option (Grid 12) := box12112_1_gram205_leftRows.map Grid.ofRows
private theorem box12112_1_gram205_left_eq : splitChild? row12112Orientation.signs box12112_1_gram205_run0 0 0 2 3 (47594750316273) false = box12112_1_gram205_left := by decide +kernel

private def box12112_1_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram205_run0 0 0 2 3 (47594750316273) true).map Grid.toRows)
private def box12112_1_gram205_right : Option (Grid 12) := box12112_1_gram205_rightRows.map Grid.ofRows
private theorem box12112_1_gram205_right_eq : splitChild? row12112Orientation.signs box12112_1_gram205_run0 0 0 2 3 (47594750316273) true = box12112_1_gram205_right := by decide +kernel

private def box12112_1_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram205_left.bind (run row12112Orientation.signs 5 0x60828632865265326032))).map Grid.toRows)
private def box12112_1_gram206_run0 : Option (Grid 12) := box12112_1_gram206_run0Rows.map Grid.ofRows
private theorem box12112_1_gram206_run0_eq : (box12112_1_gram205_left.bind (run row12112Orientation.signs 5 0x60828632865265326032)) = box12112_1_gram206_run0 := by decide +kernel

private theorem box12112_1_gram206_run : box12112_1_gram205_left.bind (run row12112Orientation.signs 5 0x60828632865265326032) = box12112_1_gram206_run0 :=
  box12112_1_gram206_run0_eq

private def box12112_1_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram206_run0 0 0 3 6 (-14426060611487) false).map Grid.toRows)
private def box12112_1_gram206_left : Option (Grid 12) := box12112_1_gram206_leftRows.map Grid.ofRows
private theorem box12112_1_gram206_left_eq : splitChild? row12112Orientation.signs box12112_1_gram206_run0 0 0 3 6 (-14426060611487) false = box12112_1_gram206_left := by decide +kernel

private def box12112_1_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram206_run0 0 0 3 6 (-14426060611487) true).map Grid.toRows)
private def box12112_1_gram206_right : Option (Grid 12) := box12112_1_gram206_rightRows.map Grid.ofRows
private theorem box12112_1_gram206_right_eq : splitChild? row12112Orientation.signs box12112_1_gram206_run0 0 0 3 6 (-14426060611487) true = box12112_1_gram206_right := by decide +kernel

private def box12112_1_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram206_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683))).map Grid.toRows)
private def box12112_1_gram207_run0 : Option (Grid 12) := box12112_1_gram207_run0Rows.map Grid.ofRows
private theorem box12112_1_gram207_run0_eq : (box12112_1_gram206_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683)) = box12112_1_gram207_run0 := by decide +kernel

private theorem box12112_1_gram207_run : box12112_1_gram206_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683) = box12112_1_gram207_run0 :=
  box12112_1_gram207_run0_eq

def box12112_1_gram207 : Tree 12 := .close 5 0x63b77683863263b77683
private theorem box12112_1_gram207_checked : box12112_1_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram206_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram207_run (by decide +kernel)

private def box12112_1_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram206_right.bind (run row12112Orientation.signs 32 0x31b6b186b876b376b1a576b37683b5636382b37286326532b132813261325132213063b753863286b376b276b165768372838263516351628632653261326130))).map Grid.toRows)
private def box12112_1_gram208_run0 : Option (Grid 12) := box12112_1_gram208_run0Rows.map Grid.ofRows
private theorem box12112_1_gram208_run0_eq : (box12112_1_gram206_right.bind (run row12112Orientation.signs 32 0x31b6b186b876b376b1a576b37683b5636382b37286326532b132813261325132213063b753863286b376b276b165768372838263516351628632653261326130)) = box12112_1_gram208_run0 := by decide +kernel

private theorem box12112_1_gram208_run : box12112_1_gram206_right.bind (run row12112Orientation.signs 32 0x31b6b186b876b376b1a576b37683b5636382b37286326532b132813261325132213063b753863286b376b276b165768372838263516351628632653261326130) = box12112_1_gram208_run0 :=
  box12112_1_gram208_run0_eq

def box12112_1_gram208 : Tree 12 := .close 32 0x31b6b186b876b376b1a576b37683b5636382b37286326532b132813261325132213063b753863286b376b276b165768372838263516351628632653261326130
private theorem box12112_1_gram208_checked : box12112_1_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram206_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram208_run (by decide +kernel)

def box12112_1_gram206 : Tree 12 := .split 5 0x60828632865265326032 3 6 (-14426060611487) box12112_1_gram207 box12112_1_gram208
private theorem box12112_1_gram206_checked : box12112_1_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram205_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram206_run box12112_1_gram206_left_eq box12112_1_gram206_right_eq box12112_1_gram207_checked box12112_1_gram208_checked

private def box12112_1_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram205_right.bind (run row12112Orientation.signs 7 0x5120421050638652653260322130))).map Grid.toRows)
private def box12112_1_gram209_run0 : Option (Grid 12) := box12112_1_gram209_run0Rows.map Grid.ofRows
private theorem box12112_1_gram209_run0_eq : (box12112_1_gram205_right.bind (run row12112Orientation.signs 7 0x5120421050638652653260322130)) = box12112_1_gram209_run0 := by decide +kernel

private theorem box12112_1_gram209_run : box12112_1_gram205_right.bind (run row12112Orientation.signs 7 0x5120421050638652653260322130) = box12112_1_gram209_run0 :=
  box12112_1_gram209_run0_eq

private def box12112_1_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram209_run0 0 0 3 6 (-14426060611487) false).map Grid.toRows)
private def box12112_1_gram209_left : Option (Grid 12) := box12112_1_gram209_leftRows.map Grid.ofRows
private theorem box12112_1_gram209_left_eq : splitChild? row12112Orientation.signs box12112_1_gram209_run0 0 0 3 6 (-14426060611487) false = box12112_1_gram209_left := by decide +kernel

private def box12112_1_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram209_run0 0 0 3 6 (-14426060611487) true).map Grid.toRows)
private def box12112_1_gram209_right : Option (Grid 12) := box12112_1_gram209_rightRows.map Grid.ofRows
private theorem box12112_1_gram209_right_eq : splitChild? row12112Orientation.signs box12112_1_gram209_run0 0 0 3 6 (-14426060611487) true = box12112_1_gram209_right := by decide +kernel

private def box12112_1_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram209_left.bind (run row12112Orientation.signs 3 0xb26372636032))).map Grid.toRows)
private def box12112_1_gram210_run0 : Option (Grid 12) := box12112_1_gram210_run0Rows.map Grid.ofRows
private theorem box12112_1_gram210_run0_eq : (box12112_1_gram209_left.bind (run row12112Orientation.signs 3 0xb26372636032)) = box12112_1_gram210_run0 := by decide +kernel

private theorem box12112_1_gram210_run : box12112_1_gram209_left.bind (run row12112Orientation.signs 3 0xb26372636032) = box12112_1_gram210_run0 :=
  box12112_1_gram210_run0_eq

private def box12112_1_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram210_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram210_left : Option (Grid 12) := box12112_1_gram210_leftRows.map Grid.ofRows
private theorem box12112_1_gram210_left_eq : splitChild? row12112Orientation.signs box12112_1_gram210_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram210_left := by decide +kernel

private def box12112_1_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram210_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram210_right : Option (Grid 12) := box12112_1_gram210_rightRows.map Grid.ofRows
private theorem box12112_1_gram210_right_eq : splitChild? row12112Orientation.signs box12112_1_gram210_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram210_right := by decide +kernel

private theorem box12112_1_gram211_run : box12112_1_gram210_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram210_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram210_left

private def box12112_1_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram210_left 0 0 2 3 (64319593619679) false).map Grid.toRows)
private def box12112_1_gram211_left : Option (Grid 12) := box12112_1_gram211_leftRows.map Grid.ofRows
private theorem box12112_1_gram211_left_eq : splitChild? row12112Orientation.signs box12112_1_gram210_left 0 0 2 3 (64319593619679) false = box12112_1_gram211_left := by decide +kernel

private def box12112_1_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram210_left 0 0 2 3 (64319593619679) true).map Grid.toRows)
private def box12112_1_gram211_right : Option (Grid 12) := box12112_1_gram211_rightRows.map Grid.ofRows
private theorem box12112_1_gram211_right_eq : splitChild? row12112Orientation.signs box12112_1_gram210_left 0 0 2 3 (64319593619679) true = box12112_1_gram211_right := by decide +kernel

private def box12112_1_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram211_left.bind (run row12112Orientation.signs 32 0xb231b321b387b1a5b873b563b263a182b832a251b387a8b5b873b863b563b2636532b132b387b873b863b372b276b165a1947683728353829182518286328132613251322130))).map Grid.toRows)
private def box12112_1_gram212_run0 : Option (Grid 12) := box12112_1_gram212_run0Rows.map Grid.ofRows
private theorem box12112_1_gram212_run0_eq : (box12112_1_gram211_left.bind (run row12112Orientation.signs 32 0xb231b321b387b1a5b873b563b263a182b832a251b387a8b5b873b863b563b2636532b132b387b873b863b372b276b165a1947683728353829182518286328132613251322130)) = box12112_1_gram212_run0 := by decide +kernel

private def box12112_1_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram212_run0.bind (run row12112Orientation.signs 3 0xb231b321b387))).map Grid.toRows)
private def box12112_1_gram212_run32 : Option (Grid 12) := box12112_1_gram212_run32Rows.map Grid.ofRows
private theorem box12112_1_gram212_run32_eq : (box12112_1_gram212_run0.bind (run row12112Orientation.signs 3 0xb231b321b387)) = box12112_1_gram212_run32 := by decide +kernel

private theorem box12112_1_gram212_run : box12112_1_gram211_left.bind (run row12112Orientation.signs 35 0xb231b321b387b1a5b873b563b263a182b832a251b387a8b5b873b863b563b2636532b132b387b873b863b372b276b165a1947683728353829182518286328132613251322130) = box12112_1_gram212_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb231b321b387b1a5b873b563b263a182b832a251b387a8b5b873b863b563b2636532b132b387b873b863b372b276b165a1947683728353829182518286328132613251322130 box12112_1_gram212_run0_eq (box12112_1_gram212_run32_eq)

def box12112_1_gram212 : Tree 12 := .close 35 0xb231b321b387b1a5b873b563b263a182b832a251b387a8b5b873b863b563b2636532b132b387b873b863b372b276b165a1947683728353829182518286328132613251322130
private theorem box12112_1_gram212_checked : box12112_1_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram211_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram212_run (by decide +kernel)

private def box12112_1_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram211_right.bind (run row12112Orientation.signs 13 0x9071902186526532713270329271728372635382918281322130))).map Grid.toRows)
private def box12112_1_gram213_run0 : Option (Grid 12) := box12112_1_gram213_run0Rows.map Grid.ofRows
private theorem box12112_1_gram213_run0_eq : (box12112_1_gram211_right.bind (run row12112Orientation.signs 13 0x9071902186526532713270329271728372635382918281322130)) = box12112_1_gram213_run0 := by decide +kernel

private theorem box12112_1_gram213_run : box12112_1_gram211_right.bind (run row12112Orientation.signs 13 0x9071902186526532713270329271728372635382918281322130) = box12112_1_gram213_run0 :=
  box12112_1_gram213_run0_eq

private def box12112_1_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram213_run0 0 0 3 6 (-26569581703539) false).map Grid.toRows)
private def box12112_1_gram213_left : Option (Grid 12) := box12112_1_gram213_leftRows.map Grid.ofRows
private theorem box12112_1_gram213_left_eq : splitChild? row12112Orientation.signs box12112_1_gram213_run0 0 0 3 6 (-26569581703539) false = box12112_1_gram213_left := by decide +kernel

private def box12112_1_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram213_run0 0 0 3 6 (-26569581703539) true).map Grid.toRows)
private def box12112_1_gram213_right : Option (Grid 12) := box12112_1_gram213_rightRows.map Grid.ofRows
private theorem box12112_1_gram213_right_eq : splitChild? row12112Orientation.signs box12112_1_gram213_run0 0 0 3 6 (-26569581703539) true = box12112_1_gram213_right := by decide +kernel

private def box12112_1_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram213_left.bind (run row12112Orientation.signs 11 0x63106194648080638690906380639362863261326032))).map Grid.toRows)
private def box12112_1_gram214_run0 : Option (Grid 12) := box12112_1_gram214_run0Rows.map Grid.ofRows
private theorem box12112_1_gram214_run0_eq : (box12112_1_gram213_left.bind (run row12112Orientation.signs 11 0x63106194648080638690906380639362863261326032)) = box12112_1_gram214_run0 := by decide +kernel

private theorem box12112_1_gram214_run : box12112_1_gram213_left.bind (run row12112Orientation.signs 11 0x63106194648080638690906380639362863261326032) = box12112_1_gram214_run0 :=
  box12112_1_gram214_run0_eq

def box12112_1_gram214 : Tree 12 := .close 11 0x63106194648080638690906380639362863261326032
private theorem box12112_1_gram214_checked : box12112_1_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram213_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram214_run (by decide +kernel)

private def box12112_1_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram213_right.bind (run row12112Orientation.signs 15 0x918481639162863284613261619486906480906380639362863261326032))).map Grid.toRows)
private def box12112_1_gram215_run0 : Option (Grid 12) := box12112_1_gram215_run0Rows.map Grid.ofRows
private theorem box12112_1_gram215_run0_eq : (box12112_1_gram213_right.bind (run row12112Orientation.signs 15 0x918481639162863284613261619486906480906380639362863261326032)) = box12112_1_gram215_run0 := by decide +kernel

private theorem box12112_1_gram215_run : box12112_1_gram213_right.bind (run row12112Orientation.signs 15 0x918481639162863284613261619486906480906380639362863261326032) = box12112_1_gram215_run0 :=
  box12112_1_gram215_run0_eq

def box12112_1_gram215 : Tree 12 := .close 15 0x918481639162863284613261619486906480906380639362863261326032
private theorem box12112_1_gram215_checked : box12112_1_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram213_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram215_run (by decide +kernel)

def box12112_1_gram213 : Tree 12 := .split 13 0x9071902186526532713270329271728372635382918281322130 3 6 (-26569581703539) box12112_1_gram214 box12112_1_gram215
private theorem box12112_1_gram213_checked : box12112_1_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram213_run box12112_1_gram213_left_eq box12112_1_gram213_right_eq box12112_1_gram214_checked box12112_1_gram215_checked

def box12112_1_gram211 : Tree 12 := .split 0 0x0 2 3 (64319593619679) box12112_1_gram212 box12112_1_gram213
private theorem box12112_1_gram211_checked : box12112_1_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram210_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram211_run box12112_1_gram211_left_eq box12112_1_gram211_right_eq box12112_1_gram212_checked box12112_1_gram213_checked

private def box12112_1_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram210_right.bind (run row12112Orientation.signs 32 0x104242814081843184214321213032b84296928686b382b3b873b863b2636480b387b873b863b387b873b86380636082b387b873b863b387b860b873b06380636082b3767683b07380638632708186528132))).map Grid.toRows)
private def box12112_1_gram216_run0 : Option (Grid 12) := box12112_1_gram216_run0Rows.map Grid.ofRows
private theorem box12112_1_gram216_run0_eq : (box12112_1_gram210_right.bind (run row12112Orientation.signs 32 0x104242814081843184214321213032b84296928686b382b3b873b863b2636480b387b873b863b387b873b86380636082b387b873b863b387b860b873b06380636082b3767683b07380638632708186528132)) = box12112_1_gram216_run0 := by decide +kernel

private def box12112_1_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram216_run0.bind (run row12112Orientation.signs 9 0x104242814081843184214321213032b84296))).map Grid.toRows)
private def box12112_1_gram216_run32 : Option (Grid 12) := box12112_1_gram216_run32Rows.map Grid.ofRows
private theorem box12112_1_gram216_run32_eq : (box12112_1_gram216_run0.bind (run row12112Orientation.signs 9 0x104242814081843184214321213032b84296)) = box12112_1_gram216_run32 := by decide +kernel

private theorem box12112_1_gram216_run : box12112_1_gram210_right.bind (run row12112Orientation.signs 41 0x104242814081843184214321213032b84296928686b382b3b873b863b2636480b387b873b863b387b873b86380636082b387b873b863b387b860b873b06380636082b3767683b07380638632708186528132) = box12112_1_gram216_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x104242814081843184214321213032b84296928686b382b3b873b863b2636480b387b873b863b387b873b86380636082b387b873b863b387b860b873b06380636082b3767683b07380638632708186528132 box12112_1_gram216_run0_eq (box12112_1_gram216_run32_eq)

def box12112_1_gram216 : Tree 12 := .close 41 0x104242814081843184214321213032b84296928686b382b3b873b863b2636480b387b873b863b387b873b86380636082b387b873b863b387b860b873b06380636082b3767683b07380638632708186528132
private theorem box12112_1_gram216_checked : box12112_1_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram210_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram216_run (by decide +kernel)

def box12112_1_gram210 : Tree 12 := .split 3 0xb26372636032 2 8 (-85399659460456) box12112_1_gram211 box12112_1_gram216
private theorem box12112_1_gram210_checked : box12112_1_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram209_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram210_run box12112_1_gram210_left_eq box12112_1_gram210_right_eq box12112_1_gram211_checked box12112_1_gram216_checked

private def box12112_1_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram209_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_1_gram217_run0 : Option (Grid 12) := box12112_1_gram217_run0Rows.map Grid.ofRows
private theorem box12112_1_gram217_run0_eq : (box12112_1_gram209_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_1_gram217_run0 := by decide +kernel

private theorem box12112_1_gram217_run : box12112_1_gram209_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_1_gram217_run0 :=
  box12112_1_gram217_run0_eq

private def box12112_1_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram217_run0 0 0 2 8 (-85399659460456) false).map Grid.toRows)
private def box12112_1_gram217_left : Option (Grid 12) := box12112_1_gram217_leftRows.map Grid.ofRows
private theorem box12112_1_gram217_left_eq : splitChild? row12112Orientation.signs box12112_1_gram217_run0 0 0 2 8 (-85399659460456) false = box12112_1_gram217_left := by decide +kernel

private def box12112_1_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram217_run0 0 0 2 8 (-85399659460456) true).map Grid.toRows)
private def box12112_1_gram217_right : Option (Grid 12) := box12112_1_gram217_rightRows.map Grid.ofRows
private theorem box12112_1_gram217_right_eq : splitChild? row12112Orientation.signs box12112_1_gram217_run0 0 0 2 8 (-85399659460456) true = box12112_1_gram217_right := by decide +kernel

private theorem box12112_1_gram218_run : box12112_1_gram217_left.bind (run row12112Orientation.signs 0 0x0) = box12112_1_gram217_left :=
  run_from_zero row12112Orientation.signs 0 box12112_1_gram217_left

private def box12112_1_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram217_left 0 0 2 3 (64319593619679) false).map Grid.toRows)
private def box12112_1_gram218_left : Option (Grid 12) := box12112_1_gram218_leftRows.map Grid.ofRows
private theorem box12112_1_gram218_left_eq : splitChild? row12112Orientation.signs box12112_1_gram217_left 0 0 2 3 (64319593619679) false = box12112_1_gram218_left := by decide +kernel

private def box12112_1_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_1_gram217_left 0 0 2 3 (64319593619679) true).map Grid.toRows)
private def box12112_1_gram218_right : Option (Grid 12) := box12112_1_gram218_rightRows.map Grid.ofRows
private theorem box12112_1_gram218_right_eq : splitChild? row12112Orientation.signs box12112_1_gram217_left 0 0 2 3 (64319593619679) true = box12112_1_gram218_right := by decide +kernel

private def box12112_1_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram218_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_1_gram219_run0 : Option (Grid 12) := box12112_1_gram219_run0Rows.map Grid.ofRows
private theorem box12112_1_gram219_run0_eq : (box12112_1_gram218_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_1_gram219_run0 := by decide +kernel

private theorem box12112_1_gram219_run : box12112_1_gram218_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_1_gram219_run0 :=
  box12112_1_gram219_run0_eq

def box12112_1_gram219 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_1_gram219_checked : box12112_1_gram219.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram218_left = true :=
  Tree.checkToFrom_close_eq box12112_1_gram219_run (by decide +kernel)

private def box12112_1_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram218_right.bind (run row12112Orientation.signs 32 0xb273b263b321b387b1a5b873b273b563b263b372b821b321b1a5b563b263b372b172b263b372b263b3726532a1947283b2637263538291825182b1628132613251322130))).map Grid.toRows)
private def box12112_1_gram220_run0 : Option (Grid 12) := box12112_1_gram220_run0Rows.map Grid.ofRows
private theorem box12112_1_gram220_run0_eq : (box12112_1_gram218_right.bind (run row12112Orientation.signs 32 0xb273b263b321b387b1a5b873b273b563b263b372b821b321b1a5b563b263b372b172b263b372b263b3726532a1947283b2637263538291825182b1628132613251322130)) = box12112_1_gram220_run0 := by decide +kernel

private def box12112_1_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram220_run0.bind (run row12112Orientation.signs 2 0xb273b263))).map Grid.toRows)
private def box12112_1_gram220_run32 : Option (Grid 12) := box12112_1_gram220_run32Rows.map Grid.ofRows
private theorem box12112_1_gram220_run32_eq : (box12112_1_gram220_run0.bind (run row12112Orientation.signs 2 0xb273b263)) = box12112_1_gram220_run32 := by decide +kernel

private theorem box12112_1_gram220_run : box12112_1_gram218_right.bind (run row12112Orientation.signs 34 0xb273b263b321b387b1a5b873b273b563b263b372b821b321b1a5b563b263b372b172b263b372b263b3726532a1947283b2637263538291825182b1628132613251322130) = box12112_1_gram220_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb273b263b321b387b1a5b873b273b563b263b372b821b321b1a5b563b263b372b172b263b372b263b3726532a1947283b2637263538291825182b1628132613251322130 box12112_1_gram220_run0_eq (box12112_1_gram220_run32_eq)

def box12112_1_gram220 : Tree 12 := .close 34 0xb273b263b321b387b1a5b873b273b563b263b372b821b321b1a5b563b263b372b172b263b372b263b3726532a1947283b2637263538291825182b1628132613251322130
private theorem box12112_1_gram220_checked : box12112_1_gram220.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram218_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram220_run (by decide +kernel)

def box12112_1_gram218 : Tree 12 := .split 0 0x0 2 3 (64319593619679) box12112_1_gram219 box12112_1_gram220
private theorem box12112_1_gram218_checked : box12112_1_gram218.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram217_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram218_run box12112_1_gram218_left_eq box12112_1_gram218_right_eq box12112_1_gram219_checked box12112_1_gram220_checked

private def box12112_1_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram217_right.bind (run row12112Orientation.signs 19 0x6194918491828461648061948163806391826182608264808063608286328063608286528132))).map Grid.toRows)
private def box12112_1_gram221_run0 : Option (Grid 12) := box12112_1_gram221_run0Rows.map Grid.ofRows
private theorem box12112_1_gram221_run0_eq : (box12112_1_gram217_right.bind (run row12112Orientation.signs 19 0x6194918491828461648061948163806391826182608264808063608286328063608286528132)) = box12112_1_gram221_run0 := by decide +kernel

private theorem box12112_1_gram221_run : box12112_1_gram217_right.bind (run row12112Orientation.signs 19 0x6194918491828461648061948163806391826182608264808063608286328063608286528132) = box12112_1_gram221_run0 :=
  box12112_1_gram221_run0_eq

def box12112_1_gram221 : Tree 12 := .close 19 0x6194918491828461648061948163806391826182608264808063608286328063608286528132
private theorem box12112_1_gram221_checked : box12112_1_gram221.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram217_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram221_run (by decide +kernel)

def box12112_1_gram217 : Tree 12 := .split 3 0x768386526532 2 8 (-85399659460456) box12112_1_gram218 box12112_1_gram221
private theorem box12112_1_gram217_checked : box12112_1_gram217.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram209_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram217_run box12112_1_gram217_left_eq box12112_1_gram217_right_eq box12112_1_gram218_checked box12112_1_gram221_checked

def box12112_1_gram209 : Tree 12 := .split 7 0x5120421050638652653260322130 3 6 (-14426060611487) box12112_1_gram210 box12112_1_gram217
private theorem box12112_1_gram209_checked : box12112_1_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram209_run box12112_1_gram209_left_eq box12112_1_gram209_right_eq box12112_1_gram210_checked box12112_1_gram217_checked

def box12112_1_gram205 : Tree 12 := .split 1 0x7285 2 3 (47594750316273) box12112_1_gram206 box12112_1_gram209
private theorem box12112_1_gram205_checked : box12112_1_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram205_run box12112_1_gram205_left_eq box12112_1_gram205_right_eq box12112_1_gram206_checked box12112_1_gram209_checked

private def box12112_1_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_1_gram204_right.bind (run row12112Orientation.signs 14 0x61949182618281326480213092863286826380636082863232868652))).map Grid.toRows)
private def box12112_1_gram222_run0 : Option (Grid 12) := box12112_1_gram222_run0Rows.map Grid.ofRows
private theorem box12112_1_gram222_run0_eq : (box12112_1_gram204_right.bind (run row12112Orientation.signs 14 0x61949182618281326480213092863286826380636082863232868652)) = box12112_1_gram222_run0 := by decide +kernel

private theorem box12112_1_gram222_run : box12112_1_gram204_right.bind (run row12112Orientation.signs 14 0x61949182618281326480213092863286826380636082863232868652) = box12112_1_gram222_run0 :=
  box12112_1_gram222_run0_eq

def box12112_1_gram222 : Tree 12 := .close 14 0x61949182618281326480213092863286826380636082863232868652
private theorem box12112_1_gram222_checked : box12112_1_gram222.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_1_gram222_run (by decide +kernel)

def box12112_1_gram204 : Tree 12 := .split 2 0x65326130 2 8 (-61648127543458) box12112_1_gram205 box12112_1_gram222
private theorem box12112_1_gram204_checked : box12112_1_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_1_gram204_run box12112_1_gram204_left_eq box12112_1_gram204_right_eq box12112_1_gram205_checked box12112_1_gram222_checked

def box12112_1_gram170 : Tree 12 := .split 1 0x6032 3 6 (-38713102795591) box12112_1_gram171 box12112_1_gram204
theorem box12112_1_gram170_checked : box12112_1_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_1_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_1_gram170_run box12112_1_gram170_left_eq box12112_1_gram170_right_eq box12112_1_gram171_checked box12112_1_gram204_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
