module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram167_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_0_gram168_run0 : Option (Grid 12) := box12112_0_gram168_run0Rows.map Grid.ofRows
private theorem box12112_0_gram168_run0_eq : (box12112_0_gram167_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_0_gram168_run0 := by decide +kernel

private theorem box12112_0_gram168_run : box12112_0_gram167_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_0_gram168_run0 :=
  box12112_0_gram168_run0_eq

private def box12112_0_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram168_run0 0 0 3 6 (-39161985503971) false).map Grid.toRows)
private def box12112_0_gram168_left : Option (Grid 12) := box12112_0_gram168_leftRows.map Grid.ofRows
private theorem box12112_0_gram168_left_eq : splitChild? row12112Orientation.signs box12112_0_gram168_run0 0 0 3 6 (-39161985503971) false = box12112_0_gram168_left := by decide +kernel

private def box12112_0_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram168_run0 0 0 3 6 (-39161985503971) true).map Grid.toRows)
private def box12112_0_gram168_right : Option (Grid 12) := box12112_0_gram168_rightRows.map Grid.ofRows
private theorem box12112_0_gram168_right_eq : splitChild? row12112Orientation.signs box12112_0_gram168_run0 0 0 3 6 (-39161985503971) true = box12112_0_gram168_right := by decide +kernel

private def box12112_0_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram168_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_0_gram169_run0 : Option (Grid 12) := box12112_0_gram169_run0Rows.map Grid.ofRows
private theorem box12112_0_gram169_run0_eq : (box12112_0_gram168_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_0_gram169_run0 := by decide +kernel

private theorem box12112_0_gram169_run : box12112_0_gram168_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_0_gram169_run0 :=
  box12112_0_gram169_run0_eq

private def box12112_0_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram169_run0 0 0 2 8 (-61200558828428) false).map Grid.toRows)
private def box12112_0_gram169_left : Option (Grid 12) := box12112_0_gram169_leftRows.map Grid.ofRows
private theorem box12112_0_gram169_left_eq : splitChild? row12112Orientation.signs box12112_0_gram169_run0 0 0 2 8 (-61200558828428) false = box12112_0_gram169_left := by decide +kernel

private def box12112_0_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram169_run0 0 0 2 8 (-61200558828428) true).map Grid.toRows)
private def box12112_0_gram169_right : Option (Grid 12) := box12112_0_gram169_rightRows.map Grid.ofRows
private theorem box12112_0_gram169_right_eq : splitChild? row12112Orientation.signs box12112_0_gram169_run0 0 0 2 8 (-61200558828428) true = box12112_0_gram169_right := by decide +kernel

private theorem box12112_0_gram170_run : box12112_0_gram169_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram169_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram169_left

private def box12112_0_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram169_left 0 0 2 3 (47126432643654) false).map Grid.toRows)
private def box12112_0_gram170_left : Option (Grid 12) := box12112_0_gram170_leftRows.map Grid.ofRows
private theorem box12112_0_gram170_left_eq : splitChild? row12112Orientation.signs box12112_0_gram169_left 0 0 2 3 (47126432643654) false = box12112_0_gram170_left := by decide +kernel

private def box12112_0_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram169_left 0 0 2 3 (47126432643654) true).map Grid.toRows)
private def box12112_0_gram170_right : Option (Grid 12) := box12112_0_gram170_rightRows.map Grid.ofRows
private theorem box12112_0_gram170_right_eq : splitChild? row12112Orientation.signs box12112_0_gram169_left 0 0 2 3 (47126432643654) true = box12112_0_gram170_right := by decide +kernel

private def box12112_0_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram170_left.bind (run row12112Orientation.signs 3 0x728386526532))).map Grid.toRows)
private def box12112_0_gram171_run0 : Option (Grid 12) := box12112_0_gram171_run0Rows.map Grid.ofRows
private theorem box12112_0_gram171_run0_eq : (box12112_0_gram170_left.bind (run row12112Orientation.signs 3 0x728386526532)) = box12112_0_gram171_run0 := by decide +kernel

private theorem box12112_0_gram171_run : box12112_0_gram170_left.bind (run row12112Orientation.signs 3 0x728386526532) = box12112_0_gram171_run0 :=
  box12112_0_gram171_run0_eq

private def box12112_0_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram171_run0 0 0 3 6 (-63475444163566) false).map Grid.toRows)
private def box12112_0_gram171_left : Option (Grid 12) := box12112_0_gram171_leftRows.map Grid.ofRows
private theorem box12112_0_gram171_left_eq : splitChild? row12112Orientation.signs box12112_0_gram171_run0 0 0 3 6 (-63475444163566) false = box12112_0_gram171_left := by decide +kernel

private def box12112_0_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram171_run0 0 0 3 6 (-63475444163566) true).map Grid.toRows)
private def box12112_0_gram171_right : Option (Grid 12) := box12112_0_gram171_rightRows.map Grid.ofRows
private theorem box12112_0_gram171_right_eq : splitChild? row12112Orientation.signs box12112_0_gram171_run0 0 0 3 6 (-63475444163566) true = box12112_0_gram171_right := by decide +kernel

private def box12112_0_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram171_left.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_0_gram172_run0 : Option (Grid 12) := box12112_0_gram172_run0Rows.map Grid.ofRows
private theorem box12112_0_gram172_run0_eq : (box12112_0_gram171_left.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_0_gram172_run0 := by decide +kernel

private theorem box12112_0_gram172_run : box12112_0_gram171_left.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_0_gram172_run0 :=
  box12112_0_gram172_run0_eq

private def box12112_0_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram172_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram172_left : Option (Grid 12) := box12112_0_gram172_leftRows.map Grid.ofRows
private theorem box12112_0_gram172_left_eq : splitChild? row12112Orientation.signs box12112_0_gram172_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram172_left := by decide +kernel

private def box12112_0_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram172_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram172_right : Option (Grid 12) := box12112_0_gram172_rightRows.map Grid.ofRows
private theorem box12112_0_gram172_right_eq : splitChild? row12112Orientation.signs box12112_0_gram172_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram172_right := by decide +kernel

private theorem box12112_0_gram173_run : box12112_0_gram172_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram172_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram172_left

private def box12112_0_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram172_left 0 0 2 3 (30368155358782) false).map Grid.toRows)
private def box12112_0_gram173_left : Option (Grid 12) := box12112_0_gram173_leftRows.map Grid.ofRows
private theorem box12112_0_gram173_left_eq : splitChild? row12112Orientation.signs box12112_0_gram172_left 0 0 2 3 (30368155358782) false = box12112_0_gram173_left := by decide +kernel

private def box12112_0_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram172_left 0 0 2 3 (30368155358782) true).map Grid.toRows)
private def box12112_0_gram173_right : Option (Grid 12) := box12112_0_gram173_rightRows.map Grid.ofRows
private theorem box12112_0_gram173_right_eq : splitChild? row12112Orientation.signs box12112_0_gram172_left 0 0 2 3 (30368155358782) true = box12112_0_gram173_right := by decide +kernel

private def box12112_0_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram173_left.bind (run row12112Orientation.signs 22 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b372b832863263b7b376b276768372838632))).map Grid.toRows)
private def box12112_0_gram174_run0 : Option (Grid 12) := box12112_0_gram174_run0Rows.map Grid.ofRows
private theorem box12112_0_gram174_run0_eq : (box12112_0_gram173_left.bind (run row12112Orientation.signs 22 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b372b832863263b7b376b276768372838632)) = box12112_0_gram174_run0 := by decide +kernel

private theorem box12112_0_gram174_run : box12112_0_gram173_left.bind (run row12112Orientation.signs 22 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b372b832863263b7b376b276768372838632) = box12112_0_gram174_run0 :=
  box12112_0_gram174_run0_eq

def box12112_0_gram174 : Tree 12 := .close 22 0xb273b263b36263b7b3877683b273b863863263b7b3877683b873b372b832863263b7b376b276768372838632
private theorem box12112_0_gram174_checked : box12112_0_gram174.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram173_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram174_run (by decide +kernel)

private def box12112_0_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram173_right.bind (run row12112Orientation.signs 19 0x6321619464524231438142515496956353829182518293625162653281326132513292712130))).map Grid.toRows)
private def box12112_0_gram175_run0 : Option (Grid 12) := box12112_0_gram175_run0Rows.map Grid.ofRows
private theorem box12112_0_gram175_run0_eq : (box12112_0_gram173_right.bind (run row12112Orientation.signs 19 0x6321619464524231438142515496956353829182518293625162653281326132513292712130)) = box12112_0_gram175_run0 := by decide +kernel

private theorem box12112_0_gram175_run : box12112_0_gram173_right.bind (run row12112Orientation.signs 19 0x6321619464524231438142515496956353829182518293625162653281326132513292712130) = box12112_0_gram175_run0 :=
  box12112_0_gram175_run0_eq

def box12112_0_gram175 : Tree 12 := .close 19 0x6321619464524231438142515496956353829182518293625162653281326132513292712130
private theorem box12112_0_gram175_checked : box12112_0_gram175.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram173_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram175_run (by decide +kernel)

def box12112_0_gram173 : Tree 12 := .split 0 0x0 2 3 (30368155358782) box12112_0_gram174 box12112_0_gram175
private theorem box12112_0_gram173_checked : box12112_0_gram173.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram172_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram173_run box12112_0_gram173_left_eq box12112_0_gram173_right_eq box12112_0_gram174_checked box12112_0_gram175_checked

private def box12112_0_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram172_right.bind (run row12112Orientation.signs 8 0x63b77683863263b7768363b776838632))).map Grid.toRows)
private def box12112_0_gram176_run0 : Option (Grid 12) := box12112_0_gram176_run0Rows.map Grid.ofRows
private theorem box12112_0_gram176_run0_eq : (box12112_0_gram172_right.bind (run row12112Orientation.signs 8 0x63b77683863263b7768363b776838632)) = box12112_0_gram176_run0 := by decide +kernel

private theorem box12112_0_gram176_run : box12112_0_gram172_right.bind (run row12112Orientation.signs 8 0x63b77683863263b7768363b776838632) = box12112_0_gram176_run0 :=
  box12112_0_gram176_run0_eq

def box12112_0_gram176 : Tree 12 := .close 8 0x63b77683863263b7768363b776838632
private theorem box12112_0_gram176_checked : box12112_0_gram176.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram172_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram176_run (by decide +kernel)

def box12112_0_gram172 : Tree 12 := .split 3 0x6130b2636032 2 8 (-84995899205687) box12112_0_gram173 box12112_0_gram176
private theorem box12112_0_gram172_checked : box12112_0_gram172.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram171_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram172_run box12112_0_gram172_left_eq box12112_0_gram172_right_eq box12112_0_gram173_checked box12112_0_gram176_checked

private def box12112_0_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram171_right.bind (run row12112Orientation.signs 10 0x9283b87393629286b376b2767683863286526532))).map Grid.toRows)
private def box12112_0_gram177_run0 : Option (Grid 12) := box12112_0_gram177_run0Rows.map Grid.ofRows
private theorem box12112_0_gram177_run0_eq : (box12112_0_gram171_right.bind (run row12112Orientation.signs 10 0x9283b87393629286b376b2767683863286526532)) = box12112_0_gram177_run0 := by decide +kernel

private theorem box12112_0_gram177_run : box12112_0_gram171_right.bind (run row12112Orientation.signs 10 0x9283b87393629286b376b2767683863286526532) = box12112_0_gram177_run0 :=
  box12112_0_gram177_run0_eq

private def box12112_0_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram177_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram177_left : Option (Grid 12) := box12112_0_gram177_leftRows.map Grid.ofRows
private theorem box12112_0_gram177_left_eq : splitChild? row12112Orientation.signs box12112_0_gram177_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram177_left := by decide +kernel

private def box12112_0_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram177_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram177_right : Option (Grid 12) := box12112_0_gram177_rightRows.map Grid.ofRows
private theorem box12112_0_gram177_right_eq : splitChild? row12112Orientation.signs box12112_0_gram177_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram177_right := by decide +kernel

private def box12112_0_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram177_left.bind (run row12112Orientation.signs 20 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283))).map Grid.toRows)
private def box12112_0_gram178_run0 : Option (Grid 12) := box12112_0_gram178_run0Rows.map Grid.ofRows
private theorem box12112_0_gram178_run0_eq : (box12112_0_gram177_left.bind (run row12112Orientation.signs 20 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283)) = box12112_0_gram178_run0 := by decide +kernel

private theorem box12112_0_gram178_run : box12112_0_gram177_left.bind (run row12112Orientation.signs 20 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283) = box12112_0_gram178_run0 :=
  box12112_0_gram178_run0_eq

def box12112_0_gram178 : Tree 12 := .close 20 0x9286927686b376b3b873b387b873b863b387b873b863b387b873b832b387b832b873b372b2767283
private theorem box12112_0_gram178_checked : box12112_0_gram178.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram177_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram178_run (by decide +kernel)

private def box12112_0_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram177_right.bind (run row12112Orientation.signs 8 0x76b37683863263b7b3877683b8328632))).map Grid.toRows)
private def box12112_0_gram179_run0 : Option (Grid 12) := box12112_0_gram179_run0Rows.map Grid.ofRows
private theorem box12112_0_gram179_run0_eq : (box12112_0_gram177_right.bind (run row12112Orientation.signs 8 0x76b37683863263b7b3877683b8328632)) = box12112_0_gram179_run0 := by decide +kernel

private theorem box12112_0_gram179_run : box12112_0_gram177_right.bind (run row12112Orientation.signs 8 0x76b37683863263b7b3877683b8328632) = box12112_0_gram179_run0 :=
  box12112_0_gram179_run0_eq

def box12112_0_gram179 : Tree 12 := .close 8 0x76b37683863263b7b3877683b8328632
private theorem box12112_0_gram179_checked : box12112_0_gram179.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram177_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram179_run (by decide +kernel)

def box12112_0_gram177 : Tree 12 := .split 10 0x9283b87393629286b376b2767683863286526532 2 8 (-84995899205687) box12112_0_gram178 box12112_0_gram179
private theorem box12112_0_gram177_checked : box12112_0_gram177.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram171_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram177_run box12112_0_gram177_left_eq box12112_0_gram177_right_eq box12112_0_gram178_checked box12112_0_gram179_checked

def box12112_0_gram171 : Tree 12 := .split 3 0x728386526532 3 6 (-63475444163566) box12112_0_gram172 box12112_0_gram177
private theorem box12112_0_gram171_checked : box12112_0_gram171.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram170_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram171_run box12112_0_gram171_left_eq box12112_0_gram171_right_eq box12112_0_gram172_checked box12112_0_gram177_checked

private def box12112_0_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram170_right.bind (run row12112Orientation.signs 3 0x6130b2636032))).map Grid.toRows)
private def box12112_0_gram180_run0 : Option (Grid 12) := box12112_0_gram180_run0Rows.map Grid.ofRows
private theorem box12112_0_gram180_run0_eq : (box12112_0_gram170_right.bind (run row12112Orientation.signs 3 0x6130b2636032)) = box12112_0_gram180_run0 := by decide +kernel

private theorem box12112_0_gram180_run : box12112_0_gram170_right.bind (run row12112Orientation.signs 3 0x6130b2636032) = box12112_0_gram180_run0 :=
  box12112_0_gram180_run0_eq

private def box12112_0_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram180_run0 0 0 3 6 (-63475444163566) false).map Grid.toRows)
private def box12112_0_gram180_left : Option (Grid 12) := box12112_0_gram180_leftRows.map Grid.ofRows
private theorem box12112_0_gram180_left_eq : splitChild? row12112Orientation.signs box12112_0_gram180_run0 0 0 3 6 (-63475444163566) false = box12112_0_gram180_left := by decide +kernel

private def box12112_0_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram180_run0 0 0 3 6 (-63475444163566) true).map Grid.toRows)
private def box12112_0_gram180_right : Option (Grid 12) := box12112_0_gram180_rightRows.map Grid.ofRows
private theorem box12112_0_gram180_right_eq : splitChild? row12112Orientation.signs box12112_0_gram180_run0 0 0 3 6 (-63475444163566) true = box12112_0_gram180_right := by decide +kernel

private def box12112_0_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram180_left.bind (run row12112Orientation.signs 2 0x50636532))).map Grid.toRows)
private def box12112_0_gram181_run0 : Option (Grid 12) := box12112_0_gram181_run0Rows.map Grid.ofRows
private theorem box12112_0_gram181_run0_eq : (box12112_0_gram180_left.bind (run row12112Orientation.signs 2 0x50636532)) = box12112_0_gram181_run0 := by decide +kernel

private theorem box12112_0_gram181_run : box12112_0_gram180_left.bind (run row12112Orientation.signs 2 0x50636532) = box12112_0_gram181_run0 :=
  box12112_0_gram181_run0_eq

private def box12112_0_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram181_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram181_left : Option (Grid 12) := box12112_0_gram181_leftRows.map Grid.ofRows
private theorem box12112_0_gram181_left_eq : splitChild? row12112Orientation.signs box12112_0_gram181_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram181_left := by decide +kernel

private def box12112_0_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram181_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram181_right : Option (Grid 12) := box12112_0_gram181_rightRows.map Grid.ofRows
private theorem box12112_0_gram181_right_eq : splitChild? row12112Orientation.signs box12112_0_gram181_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram181_right := by decide +kernel

private def box12112_0_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram181_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_0_gram182_run0 : Option (Grid 12) := box12112_0_gram182_run0Rows.map Grid.ofRows
private theorem box12112_0_gram182_run0_eq : (box12112_0_gram181_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_0_gram182_run0 := by decide +kernel

private theorem box12112_0_gram182_run : box12112_0_gram181_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_0_gram182_run0 :=
  box12112_0_gram182_run0_eq

private def box12112_0_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram182_run0 0 0 2 3 (63884709928526) false).map Grid.toRows)
private def box12112_0_gram182_left : Option (Grid 12) := box12112_0_gram182_leftRows.map Grid.ofRows
private theorem box12112_0_gram182_left_eq : splitChild? row12112Orientation.signs box12112_0_gram182_run0 0 0 2 3 (63884709928526) false = box12112_0_gram182_left := by decide +kernel

private def box12112_0_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram182_run0 0 0 2 3 (63884709928526) true).map Grid.toRows)
private def box12112_0_gram182_right : Option (Grid 12) := box12112_0_gram182_rightRows.map Grid.ofRows
private theorem box12112_0_gram182_right_eq : splitChild? row12112Orientation.signs box12112_0_gram182_run0 0 0 2 3 (63884709928526) true = box12112_0_gram182_right := by decide +kernel

private def box12112_0_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram182_left.bind (run row12112Orientation.signs 17 0x92869285956286528632659882969285956353829562936286528632653292712130))).map Grid.toRows)
private def box12112_0_gram183_run0 : Option (Grid 12) := box12112_0_gram183_run0Rows.map Grid.ofRows
private theorem box12112_0_gram183_run0_eq : (box12112_0_gram182_left.bind (run row12112Orientation.signs 17 0x92869285956286528632659882969285956353829562936286528632653292712130)) = box12112_0_gram183_run0 := by decide +kernel

private theorem box12112_0_gram183_run : box12112_0_gram182_left.bind (run row12112Orientation.signs 17 0x92869285956286528632659882969285956353829562936286528632653292712130) = box12112_0_gram183_run0 :=
  box12112_0_gram183_run0_eq

def box12112_0_gram183 : Tree 12 := .close 17 0x92869285956286528632659882969285956353829562936286528632653292712130
private theorem box12112_0_gram183_checked : box12112_0_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram183_run (by decide +kernel)

private def box12112_0_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram182_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130))).map Grid.toRows)
private def box12112_0_gram184_run0 : Option (Grid 12) := box12112_0_gram184_run0Rows.map Grid.ofRows
private theorem box12112_0_gram184_run0_eq : (box12112_0_gram182_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130)) = box12112_0_gram184_run0 := by decide +kernel

private theorem box12112_0_gram184_run : box12112_0_gram182_right.bind (run row12112Orientation.signs 8 0x82969285956395628632653292712130) = box12112_0_gram184_run0 :=
  box12112_0_gram184_run0_eq

def box12112_0_gram184 : Tree 12 := .close 8 0x82969285956395628632653292712130
private theorem box12112_0_gram184_checked : box12112_0_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram182_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram184_run (by decide +kernel)

def box12112_0_gram182 : Tree 12 := .split 1 0x7283 2 3 (63884709928526) box12112_0_gram183 box12112_0_gram184
private theorem box12112_0_gram182_checked : box12112_0_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram181_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram182_run box12112_0_gram182_left_eq box12112_0_gram182_right_eq box12112_0_gram183_checked box12112_0_gram184_checked

private def box12112_0_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram181_right.bind (run row12112Orientation.signs 2 0x51208652))).map Grid.toRows)
private def box12112_0_gram185_run0 : Option (Grid 12) := box12112_0_gram185_run0Rows.map Grid.ofRows
private theorem box12112_0_gram185_run0_eq : (box12112_0_gram181_right.bind (run row12112Orientation.signs 2 0x51208652)) = box12112_0_gram185_run0 := by decide +kernel

private theorem box12112_0_gram185_run : box12112_0_gram181_right.bind (run row12112Orientation.signs 2 0x51208652) = box12112_0_gram185_run0 :=
  box12112_0_gram185_run0_eq

private def box12112_0_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram185_run0 0 0 2 3 (63884709928526) false).map Grid.toRows)
private def box12112_0_gram185_left : Option (Grid 12) := box12112_0_gram185_leftRows.map Grid.ofRows
private theorem box12112_0_gram185_left_eq : splitChild? row12112Orientation.signs box12112_0_gram185_run0 0 0 2 3 (63884709928526) false = box12112_0_gram185_left := by decide +kernel

private def box12112_0_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram185_run0 0 0 2 3 (63884709928526) true).map Grid.toRows)
private def box12112_0_gram185_right : Option (Grid 12) := box12112_0_gram185_rightRows.map Grid.ofRows
private theorem box12112_0_gram185_right_eq : splitChild? row12112Orientation.signs box12112_0_gram185_run0 0 0 2 3 (63884709928526) true = box12112_0_gram185_right := by decide +kernel

private def box12112_0_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram185_left.bind (run row12112Orientation.signs 12 0x619491848461619491826480863281326132803260322130))).map Grid.toRows)
private def box12112_0_gram186_run0 : Option (Grid 12) := box12112_0_gram186_run0Rows.map Grid.ofRows
private theorem box12112_0_gram186_run0_eq : (box12112_0_gram185_left.bind (run row12112Orientation.signs 12 0x619491848461619491826480863281326132803260322130)) = box12112_0_gram186_run0 := by decide +kernel

private theorem box12112_0_gram186_run : box12112_0_gram185_left.bind (run row12112Orientation.signs 12 0x619491848461619491826480863281326132803260322130) = box12112_0_gram186_run0 :=
  box12112_0_gram186_run0_eq

def box12112_0_gram186 : Tree 12 := .close 12 0x619491848461619491826480863281326132803260322130
private theorem box12112_0_gram186_checked : box12112_0_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram185_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram186_run (by decide +kernel)

private def box12112_0_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram185_right.bind (run row12112Orientation.signs 27 0x6194648084a9a985956395829271a821a182a251a1949182936292868632865265327283538251828132613251328032603292712130))).map Grid.toRows)
private def box12112_0_gram187_run0 : Option (Grid 12) := box12112_0_gram187_run0Rows.map Grid.ofRows
private theorem box12112_0_gram187_run0_eq : (box12112_0_gram185_right.bind (run row12112Orientation.signs 27 0x6194648084a9a985956395829271a821a182a251a1949182936292868632865265327283538251828132613251328032603292712130)) = box12112_0_gram187_run0 := by decide +kernel

private theorem box12112_0_gram187_run : box12112_0_gram185_right.bind (run row12112Orientation.signs 27 0x6194648084a9a985956395829271a821a182a251a1949182936292868632865265327283538251828132613251328032603292712130) = box12112_0_gram187_run0 :=
  box12112_0_gram187_run0_eq

def box12112_0_gram187 : Tree 12 := .close 27 0x6194648084a9a985956395829271a821a182a251a1949182936292868632865265327283538251828132613251328032603292712130
private theorem box12112_0_gram187_checked : box12112_0_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram185_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram187_run (by decide +kernel)

def box12112_0_gram185 : Tree 12 := .split 2 0x51208652 2 3 (63884709928526) box12112_0_gram186 box12112_0_gram187
private theorem box12112_0_gram185_checked : box12112_0_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram181_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram185_run box12112_0_gram185_left_eq box12112_0_gram185_right_eq box12112_0_gram186_checked box12112_0_gram187_checked

def box12112_0_gram181 : Tree 12 := .split 2 0x50636532 2 8 (-84995899205687) box12112_0_gram182 box12112_0_gram185
private theorem box12112_0_gram181_checked : box12112_0_gram181.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram180_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram181_run box12112_0_gram181_left_eq box12112_0_gram181_right_eq box12112_0_gram182_checked box12112_0_gram185_checked

private def box12112_0_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram180_right.bind (run row12112Orientation.signs 4 0x5120726350636532))).map Grid.toRows)
private def box12112_0_gram188_run0 : Option (Grid 12) := box12112_0_gram188_run0Rows.map Grid.ofRows
private theorem box12112_0_gram188_run0_eq : (box12112_0_gram180_right.bind (run row12112Orientation.signs 4 0x5120726350636532)) = box12112_0_gram188_run0 := by decide +kernel

private theorem box12112_0_gram188_run : box12112_0_gram180_right.bind (run row12112Orientation.signs 4 0x5120726350636532) = box12112_0_gram188_run0 :=
  box12112_0_gram188_run0_eq

private def box12112_0_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram188_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram188_left : Option (Grid 12) := box12112_0_gram188_leftRows.map Grid.ofRows
private theorem box12112_0_gram188_left_eq : splitChild? row12112Orientation.signs box12112_0_gram188_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram188_left := by decide +kernel

private def box12112_0_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram188_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram188_right : Option (Grid 12) := box12112_0_gram188_rightRows.map Grid.ofRows
private theorem box12112_0_gram188_right_eq : splitChild? row12112Orientation.signs box12112_0_gram188_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram188_right := by decide +kernel

private def box12112_0_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram188_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_0_gram189_run0 : Option (Grid 12) := box12112_0_gram189_run0Rows.map Grid.ofRows
private theorem box12112_0_gram189_run0_eq : (box12112_0_gram188_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_0_gram189_run0 := by decide +kernel

private theorem box12112_0_gram189_run : box12112_0_gram188_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_0_gram189_run0 :=
  box12112_0_gram189_run0_eq

private def box12112_0_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram189_run0 0 0 2 3 (63884709928526) false).map Grid.toRows)
private def box12112_0_gram189_left : Option (Grid 12) := box12112_0_gram189_leftRows.map Grid.ofRows
private theorem box12112_0_gram189_left_eq : splitChild? row12112Orientation.signs box12112_0_gram189_run0 0 0 2 3 (63884709928526) false = box12112_0_gram189_left := by decide +kernel

private def box12112_0_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram189_run0 0 0 2 3 (63884709928526) true).map Grid.toRows)
private def box12112_0_gram189_right : Option (Grid 12) := box12112_0_gram189_rightRows.map Grid.ofRows
private theorem box12112_0_gram189_right_eq : splitChild? row12112Orientation.signs box12112_0_gram189_run0 0 0 2 3 (63884709928526) true = box12112_0_gram189_right := by decide +kernel

private def box12112_0_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram189_left.bind (run row12112Orientation.signs 32 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182b372a821a285b263b372a821a285b263b372a821a285b263b372a821b2767683863265327132a251a19472835382918251828652653281326132513260322130))).map Grid.toRows)
private def box12112_0_gram190_run0 : Option (Grid 12) := box12112_0_gram190_run0Rows.map Grid.ofRows
private theorem box12112_0_gram190_run0_eq : (box12112_0_gram189_left.bind (run row12112Orientation.signs 32 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182b372a821a285b263b372a821a285b263b372a821a285b263b372a821b2767683863265327132a251a19472835382918251828652653281326132513260322130)) = box12112_0_gram190_run0 := by decide +kernel

private def box12112_0_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram190_run0.bind (run row12112Orientation.signs 26 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182))).map Grid.toRows)
private def box12112_0_gram190_run32 : Option (Grid 12) := box12112_0_gram190_run32Rows.map Grid.ofRows
private theorem box12112_0_gram190_run32_eq : (box12112_0_gram190_run0.bind (run row12112Orientation.signs 26 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182)) = box12112_0_gram190_run32 := by decide +kernel

private theorem box12112_0_gram190_run : box12112_0_gram189_left.bind (run row12112Orientation.signs 58 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182b372a821a285b263b372a821a285b263b372a821a285b263b372a821b2767683863265327132a251a19472835382918251828652653281326132513260322130) = box12112_0_gram190_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182b372a821a285b263b372a821a285b263b372a821a285b263b372a821b2767683863265327132a251a19472835382918251828652653281326132513260322130 box12112_0_gram190_run0_eq (box12112_0_gram190_run32_eq)

def box12112_0_gram190 : Tree 12 := .close 58 0x631061a4a6b3a653b372a321a6b7a3b6a28576b3b263a653a182b372a821a721a321a3b7a285b263b372a352a821a285b263a182b372a821a285b263b372a821a285b263b372a821a285b263b372a821b2767683863265327132a251a19472835382918251828652653281326132513260322130
private theorem box12112_0_gram190_checked : box12112_0_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram190_run (by decide +kernel)

private def box12112_0_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram189_right.bind (run row12112Orientation.signs 23 0x61946480849191829286869086929271907190737132703272839182936290628632813261328032603292712130))).map Grid.toRows)
private def box12112_0_gram191_run0 : Option (Grid 12) := box12112_0_gram191_run0Rows.map Grid.ofRows
private theorem box12112_0_gram191_run0_eq : (box12112_0_gram189_right.bind (run row12112Orientation.signs 23 0x61946480849191829286869086929271907190737132703272839182936290628632813261328032603292712130)) = box12112_0_gram191_run0 := by decide +kernel

private theorem box12112_0_gram191_run : box12112_0_gram189_right.bind (run row12112Orientation.signs 23 0x61946480849191829286869086929271907190737132703272839182936290628632813261328032603292712130) = box12112_0_gram191_run0 :=
  box12112_0_gram191_run0_eq

def box12112_0_gram191 : Tree 12 := .close 23 0x61946480849191829286869086929271907190737132703272839182936290628632813261328032603292712130
private theorem box12112_0_gram191_checked : box12112_0_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram191_run (by decide +kernel)

def box12112_0_gram189 : Tree 12 := .split 1 0x7283 2 3 (63884709928526) box12112_0_gram190 box12112_0_gram191
private theorem box12112_0_gram189_checked : box12112_0_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram189_run box12112_0_gram189_left_eq box12112_0_gram189_right_eq box12112_0_gram190_checked box12112_0_gram191_checked

private def box12112_0_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram188_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_0_gram192_run0 : Option (Grid 12) := box12112_0_gram192_run0Rows.map Grid.ofRows
private theorem box12112_0_gram192_run0_eq : (box12112_0_gram188_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_0_gram192_run0 := by decide +kernel

private theorem box12112_0_gram192_run : box12112_0_gram188_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_0_gram192_run0 :=
  box12112_0_gram192_run0_eq

private def box12112_0_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram192_run0 0 0 2 3 (63884709928526) false).map Grid.toRows)
private def box12112_0_gram192_left : Option (Grid 12) := box12112_0_gram192_leftRows.map Grid.ofRows
private theorem box12112_0_gram192_left_eq : splitChild? row12112Orientation.signs box12112_0_gram192_run0 0 0 2 3 (63884709928526) false = box12112_0_gram192_left := by decide +kernel

private def box12112_0_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram192_run0 0 0 2 3 (63884709928526) true).map Grid.toRows)
private def box12112_0_gram192_right : Option (Grid 12) := box12112_0_gram192_rightRows.map Grid.ofRows
private theorem box12112_0_gram192_right_eq : splitChild? row12112Orientation.signs box12112_0_gram192_run0 0 0 2 3 (63884709928526) true = box12112_0_gram192_right := by decide +kernel

private def box12112_0_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram192_left.bind (run row12112Orientation.signs 13 0x6194918484616480619460326480918286328132613280322130))).map Grid.toRows)
private def box12112_0_gram193_run0 : Option (Grid 12) := box12112_0_gram193_run0Rows.map Grid.ofRows
private theorem box12112_0_gram193_run0_eq : (box12112_0_gram192_left.bind (run row12112Orientation.signs 13 0x6194918484616480619460326480918286328132613280322130)) = box12112_0_gram193_run0 := by decide +kernel

private theorem box12112_0_gram193_run : box12112_0_gram192_left.bind (run row12112Orientation.signs 13 0x6194918484616480619460326480918286328132613280322130) = box12112_0_gram193_run0 :=
  box12112_0_gram193_run0_eq

def box12112_0_gram193 : Tree 12 := .close 13 0x6194918484616480619460326480918286328132613280322130
private theorem box12112_0_gram193_checked : box12112_0_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram192_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram193_run (by decide +kernel)

private def box12112_0_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram192_right.bind (run row12112Orientation.signs 10 0x6321619464806130918286328132803260322130))).map Grid.toRows)
private def box12112_0_gram194_run0 : Option (Grid 12) := box12112_0_gram194_run0Rows.map Grid.ofRows
private theorem box12112_0_gram194_run0_eq : (box12112_0_gram192_right.bind (run row12112Orientation.signs 10 0x6321619464806130918286328132803260322130)) = box12112_0_gram194_run0 := by decide +kernel

private theorem box12112_0_gram194_run : box12112_0_gram192_right.bind (run row12112Orientation.signs 10 0x6321619464806130918286328132803260322130) = box12112_0_gram194_run0 :=
  box12112_0_gram194_run0_eq

def box12112_0_gram194 : Tree 12 := .close 10 0x6321619464806130918286328132803260322130
private theorem box12112_0_gram194_checked : box12112_0_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram192_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram194_run (by decide +kernel)

def box12112_0_gram192 : Tree 12 := .split 1 0x8652 2 3 (63884709928526) box12112_0_gram193 box12112_0_gram194
private theorem box12112_0_gram192_checked : box12112_0_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram188_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram192_run box12112_0_gram192_left_eq box12112_0_gram192_right_eq box12112_0_gram193_checked box12112_0_gram194_checked

def box12112_0_gram188 : Tree 12 := .split 4 0x5120726350636532 2 8 (-84995899205687) box12112_0_gram189 box12112_0_gram192
private theorem box12112_0_gram188_checked : box12112_0_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram180_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram188_run box12112_0_gram188_left_eq box12112_0_gram188_right_eq box12112_0_gram189_checked box12112_0_gram192_checked

def box12112_0_gram180 : Tree 12 := .split 3 0x6130b2636032 3 6 (-63475444163566) box12112_0_gram181 box12112_0_gram188
private theorem box12112_0_gram180_checked : box12112_0_gram180.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram170_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram180_run box12112_0_gram180_left_eq box12112_0_gram180_right_eq box12112_0_gram181_checked box12112_0_gram188_checked

def box12112_0_gram170 : Tree 12 := .split 0 0x0 2 3 (47126432643654) box12112_0_gram171 box12112_0_gram180
private theorem box12112_0_gram170_checked : box12112_0_gram170.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram169_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram170_run box12112_0_gram170_left_eq box12112_0_gram170_right_eq box12112_0_gram171_checked box12112_0_gram180_checked

private def box12112_0_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram169_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_0_gram195_run0 : Option (Grid 12) := box12112_0_gram195_run0Rows.map Grid.ofRows
private theorem box12112_0_gram195_run0_eq : (box12112_0_gram169_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_0_gram195_run0 := by decide +kernel

private theorem box12112_0_gram195_run : box12112_0_gram169_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_0_gram195_run0 :=
  box12112_0_gram195_run0_eq

private def box12112_0_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram195_run0 0 0 2 3 (47126432643654) false).map Grid.toRows)
private def box12112_0_gram195_left : Option (Grid 12) := box12112_0_gram195_leftRows.map Grid.ofRows
private theorem box12112_0_gram195_left_eq : splitChild? row12112Orientation.signs box12112_0_gram195_run0 0 0 2 3 (47126432643654) false = box12112_0_gram195_left := by decide +kernel

private def box12112_0_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram195_run0 0 0 2 3 (47126432643654) true).map Grid.toRows)
private def box12112_0_gram195_right : Option (Grid 12) := box12112_0_gram195_rightRows.map Grid.ofRows
private theorem box12112_0_gram195_right_eq : splitChild? row12112Orientation.signs box12112_0_gram195_run0 0 0 2 3 (47126432643654) true = box12112_0_gram195_right := by decide +kernel

private def box12112_0_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram195_left.bind (run row12112Orientation.signs 15 0x804140318421429892838073936281327032438192712180728381322130))).map Grid.toRows)
private def box12112_0_gram196_run0 : Option (Grid 12) := box12112_0_gram196_run0Rows.map Grid.ofRows
private theorem box12112_0_gram196_run0_eq : (box12112_0_gram195_left.bind (run row12112Orientation.signs 15 0x804140318421429892838073936281327032438192712180728381322130)) = box12112_0_gram196_run0 := by decide +kernel

private theorem box12112_0_gram196_run : box12112_0_gram195_left.bind (run row12112Orientation.signs 15 0x804140318421429892838073936281327032438192712180728381322130) = box12112_0_gram196_run0 :=
  box12112_0_gram196_run0_eq

def box12112_0_gram196 : Tree 12 := .close 15 0x804140318421429892838073936281327032438192712180728381322130
private theorem box12112_0_gram196_checked : box12112_0_gram196.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram195_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram196_run (by decide +kernel)

private def box12112_0_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram195_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_0_gram197_run0 : Option (Grid 12) := box12112_0_gram197_run0Rows.map Grid.ofRows
private theorem box12112_0_gram197_run0_eq : (box12112_0_gram195_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_0_gram197_run0 := by decide +kernel

private theorem box12112_0_gram197_run : box12112_0_gram195_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_0_gram197_run0 :=
  box12112_0_gram197_run0_eq

def box12112_0_gram197 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_0_gram197_checked : box12112_0_gram197.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram195_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram197_run (by decide +kernel)

def box12112_0_gram195 : Tree 12 := .split 1 0x4285 2 3 (47126432643654) box12112_0_gram196 box12112_0_gram197
private theorem box12112_0_gram195_checked : box12112_0_gram195.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram169_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram195_run box12112_0_gram195_left_eq box12112_0_gram195_right_eq box12112_0_gram196_checked box12112_0_gram197_checked

def box12112_0_gram169 : Tree 12 := .split 1 0x7263 2 8 (-61200558828428) box12112_0_gram170 box12112_0_gram195
private theorem box12112_0_gram169_checked : box12112_0_gram169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram168_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram169_run box12112_0_gram169_left_eq box12112_0_gram169_right_eq box12112_0_gram170_checked box12112_0_gram195_checked

private def box12112_0_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram168_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_0_gram198_run0 : Option (Grid 12) := box12112_0_gram198_run0Rows.map Grid.ofRows
private theorem box12112_0_gram198_run0_eq : (box12112_0_gram168_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_0_gram198_run0 := by decide +kernel

private theorem box12112_0_gram198_run : box12112_0_gram168_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_0_gram198_run0 :=
  box12112_0_gram198_run0_eq

private def box12112_0_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram198_run0 0 0 2 8 (-61200558828428) false).map Grid.toRows)
private def box12112_0_gram198_left : Option (Grid 12) := box12112_0_gram198_leftRows.map Grid.ofRows
private theorem box12112_0_gram198_left_eq : splitChild? row12112Orientation.signs box12112_0_gram198_run0 0 0 2 8 (-61200558828428) false = box12112_0_gram198_left := by decide +kernel

private def box12112_0_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram198_run0 0 0 2 8 (-61200558828428) true).map Grid.toRows)
private def box12112_0_gram198_right : Option (Grid 12) := box12112_0_gram198_rightRows.map Grid.ofRows
private theorem box12112_0_gram198_right_eq : splitChild? row12112Orientation.signs box12112_0_gram198_run0 0 0 2 8 (-61200558828428) true = box12112_0_gram198_right := by decide +kernel

private def box12112_0_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram198_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_0_gram199_run0 : Option (Grid 12) := box12112_0_gram199_run0Rows.map Grid.ofRows
private theorem box12112_0_gram199_run0_eq : (box12112_0_gram198_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_0_gram199_run0 := by decide +kernel

private theorem box12112_0_gram199_run : box12112_0_gram198_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_0_gram199_run0 :=
  box12112_0_gram199_run0_eq

private def box12112_0_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram199_run0 0 0 2 3 (47126432643654) false).map Grid.toRows)
private def box12112_0_gram199_left : Option (Grid 12) := box12112_0_gram199_leftRows.map Grid.ofRows
private theorem box12112_0_gram199_left_eq : splitChild? row12112Orientation.signs box12112_0_gram199_run0 0 0 2 3 (47126432643654) false = box12112_0_gram199_left := by decide +kernel

private def box12112_0_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram199_run0 0 0 2 3 (47126432643654) true).map Grid.toRows)
private def box12112_0_gram199_right : Option (Grid 12) := box12112_0_gram199_rightRows.map Grid.ofRows
private theorem box12112_0_gram199_right_eq : splitChild? row12112Orientation.signs box12112_0_gram199_run0 0 0 2 3 (47126432643654) true = box12112_0_gram199_right := by decide +kernel

private def box12112_0_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram199_left.bind (run row12112Orientation.signs 6 0xb27386327283638286526532))).map Grid.toRows)
private def box12112_0_gram200_run0 : Option (Grid 12) := box12112_0_gram200_run0Rows.map Grid.ofRows
private theorem box12112_0_gram200_run0_eq : (box12112_0_gram199_left.bind (run row12112Orientation.signs 6 0xb27386327283638286526532)) = box12112_0_gram200_run0 := by decide +kernel

private theorem box12112_0_gram200_run : box12112_0_gram199_left.bind (run row12112Orientation.signs 6 0xb27386327283638286526532) = box12112_0_gram200_run0 :=
  box12112_0_gram200_run0_eq

private def box12112_0_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram200_run0 0 0 3 6 (-15097397253307) false).map Grid.toRows)
private def box12112_0_gram200_left : Option (Grid 12) := box12112_0_gram200_leftRows.map Grid.ofRows
private theorem box12112_0_gram200_left_eq : splitChild? row12112Orientation.signs box12112_0_gram200_run0 0 0 3 6 (-15097397253307) false = box12112_0_gram200_left := by decide +kernel

private def box12112_0_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram200_run0 0 0 3 6 (-15097397253307) true).map Grid.toRows)
private def box12112_0_gram200_right : Option (Grid 12) := box12112_0_gram200_rightRows.map Grid.ofRows
private theorem box12112_0_gram200_right_eq : splitChild? row12112Orientation.signs box12112_0_gram200_run0 0 0 3 6 (-15097397253307) true = box12112_0_gram200_right := by decide +kernel

private def box12112_0_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram200_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683))).map Grid.toRows)
private def box12112_0_gram201_run0 : Option (Grid 12) := box12112_0_gram201_run0Rows.map Grid.ofRows
private theorem box12112_0_gram201_run0_eq : (box12112_0_gram200_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683)) = box12112_0_gram201_run0 := by decide +kernel

private theorem box12112_0_gram201_run : box12112_0_gram200_left.bind (run row12112Orientation.signs 5 0x63b77683863263b77683) = box12112_0_gram201_run0 :=
  box12112_0_gram201_run0_eq

def box12112_0_gram201 : Tree 12 := .close 5 0x63b77683863263b77683
private theorem box12112_0_gram201_checked : box12112_0_gram201.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram200_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram201_run (by decide +kernel)

private def box12112_0_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram200_right.bind (run row12112Orientation.signs 12 0x76b376836382b372863263b73286b2767683728382638632))).map Grid.toRows)
private def box12112_0_gram202_run0 : Option (Grid 12) := box12112_0_gram202_run0Rows.map Grid.ofRows
private theorem box12112_0_gram202_run0_eq : (box12112_0_gram200_right.bind (run row12112Orientation.signs 12 0x76b376836382b372863263b73286b2767683728382638632)) = box12112_0_gram202_run0 := by decide +kernel

private theorem box12112_0_gram202_run : box12112_0_gram200_right.bind (run row12112Orientation.signs 12 0x76b376836382b372863263b73286b2767683728382638632) = box12112_0_gram202_run0 :=
  box12112_0_gram202_run0_eq

def box12112_0_gram202 : Tree 12 := .close 12 0x76b376836382b372863263b73286b2767683728382638632
private theorem box12112_0_gram202_checked : box12112_0_gram202.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram200_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram202_run (by decide +kernel)

def box12112_0_gram200 : Tree 12 := .split 6 0xb27386327283638286526532 3 6 (-15097397253307) box12112_0_gram201 box12112_0_gram202
private theorem box12112_0_gram200_checked : box12112_0_gram200.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram199_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram200_run box12112_0_gram200_left_eq box12112_0_gram200_right_eq box12112_0_gram201_checked box12112_0_gram202_checked

private def box12112_0_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram199_right.bind (run row12112Orientation.signs 7 0x9271421072835162865261322130))).map Grid.toRows)
private def box12112_0_gram203_run0 : Option (Grid 12) := box12112_0_gram203_run0Rows.map Grid.ofRows
private theorem box12112_0_gram203_run0_eq : (box12112_0_gram199_right.bind (run row12112Orientation.signs 7 0x9271421072835162865261322130)) = box12112_0_gram203_run0 := by decide +kernel

private theorem box12112_0_gram203_run : box12112_0_gram199_right.bind (run row12112Orientation.signs 7 0x9271421072835162865261322130) = box12112_0_gram203_run0 :=
  box12112_0_gram203_run0_eq

private def box12112_0_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram203_run0 0 0 3 6 (-14848526844376) false).map Grid.toRows)
private def box12112_0_gram203_left : Option (Grid 12) := box12112_0_gram203_leftRows.map Grid.ofRows
private theorem box12112_0_gram203_left_eq : splitChild? row12112Orientation.signs box12112_0_gram203_run0 0 0 3 6 (-14848526844376) false = box12112_0_gram203_left := by decide +kernel

private def box12112_0_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram203_run0 0 0 3 6 (-14848526844376) true).map Grid.toRows)
private def box12112_0_gram203_right : Option (Grid 12) := box12112_0_gram203_rightRows.map Grid.ofRows
private theorem box12112_0_gram203_right_eq : splitChild? row12112Orientation.signs box12112_0_gram203_run0 0 0 3 6 (-14848526844376) true = box12112_0_gram203_right := by decide +kernel

private theorem box12112_0_gram204_run : box12112_0_gram203_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram203_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram203_left

private def box12112_0_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram203_left 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram204_left : Option (Grid 12) := box12112_0_gram204_leftRows.map Grid.ofRows
private theorem box12112_0_gram204_left_eq : splitChild? row12112Orientation.signs box12112_0_gram203_left 0 0 2 8 (-84995899205687) false = box12112_0_gram204_left := by decide +kernel

private def box12112_0_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram203_left 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram204_right : Option (Grid 12) := box12112_0_gram204_rightRows.map Grid.ofRows
private theorem box12112_0_gram204_right_eq : splitChild? row12112Orientation.signs box12112_0_gram203_left 0 0 2 8 (-84995899205687) true = box12112_0_gram204_right := by decide +kernel

private theorem box12112_0_gram205_run : box12112_0_gram204_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram204_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram204_left

private def box12112_0_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram204_left 0 0 2 3 (63884709928526) false).map Grid.toRows)
private def box12112_0_gram205_left : Option (Grid 12) := box12112_0_gram205_leftRows.map Grid.ofRows
private theorem box12112_0_gram205_left_eq : splitChild? row12112Orientation.signs box12112_0_gram204_left 0 0 2 3 (63884709928526) false = box12112_0_gram205_left := by decide +kernel

private def box12112_0_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram204_left 0 0 2 3 (63884709928526) true).map Grid.toRows)
private def box12112_0_gram205_right : Option (Grid 12) := box12112_0_gram205_rightRows.map Grid.ofRows
private theorem box12112_0_gram205_right_eq : splitChild? row12112Orientation.signs box12112_0_gram204_left 0 0 2 3 (63884709928526) true = box12112_0_gram205_right := by decide +kernel

private def box12112_0_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram205_left.bind (run row12112Orientation.signs 12 0x619491848461619464808063918286328132613260322130))).map Grid.toRows)
private def box12112_0_gram206_run0 : Option (Grid 12) := box12112_0_gram206_run0Rows.map Grid.ofRows
private theorem box12112_0_gram206_run0_eq : (box12112_0_gram205_left.bind (run row12112Orientation.signs 12 0x619491848461619464808063918286328132613260322130)) = box12112_0_gram206_run0 := by decide +kernel

private theorem box12112_0_gram206_run : box12112_0_gram205_left.bind (run row12112Orientation.signs 12 0x619491848461619464808063918286328132613260322130) = box12112_0_gram206_run0 :=
  box12112_0_gram206_run0_eq

def box12112_0_gram206 : Tree 12 := .close 12 0x619491848461619464808063918286328132613260322130
private theorem box12112_0_gram206_checked : box12112_0_gram206.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram205_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram206_run (by decide +kernel)

private def box12112_0_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram205_right.bind (run row12112Orientation.signs 32 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821a285b263b372a821a285b263a182b372a821a285b263b372a821a285b263b372a821b296a285b2639271a821a251a19472837183726391825182813251322130))).map Grid.toRows)
private def box12112_0_gram207_run0 : Option (Grid 12) := box12112_0_gram207_run0Rows.map Grid.ofRows
private theorem box12112_0_gram207_run0_eq : (box12112_0_gram205_right.bind (run row12112Orientation.signs 32 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821a285b263b372a821a285b263a182b372a821a285b263b372a821a285b263b372a821b296a285b2639271a821a251a19472837183726391825182813251322130)) = box12112_0_gram207_run0 := by decide +kernel

private def box12112_0_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram207_run0.bind (run row12112Orientation.signs 24 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821))).map Grid.toRows)
private def box12112_0_gram207_run32 : Option (Grid 12) := box12112_0_gram207_run32Rows.map Grid.ofRows
private theorem box12112_0_gram207_run32_eq : (box12112_0_gram207_run0.bind (run row12112Orientation.signs 24 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821)) = box12112_0_gram207_run32 := by decide +kernel

private theorem box12112_0_gram207_run : box12112_0_gram205_right.bind (run row12112Orientation.signs 56 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821a285b263b372a821a285b263a182b372a821a285b263b372a821a285b263b372a821b296a285b2639271a821a251a19472837183726391825182813251322130) = box12112_0_gram207_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821a285b263b372a821a285b263a182b372a821a285b263b372a821a285b263b372a821b296a285b2639271a821a251a19472837183726391825182813251322130 box12112_0_gram207_run0_eq (box12112_0_gram207_run32_eq)

private def box12112_0_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram207_run32 0 0 3 6 (-27005256174174) false).map Grid.toRows)
private def box12112_0_gram207_left : Option (Grid 12) := box12112_0_gram207_leftRows.map Grid.ofRows
private theorem box12112_0_gram207_left_eq : splitChild? row12112Orientation.signs box12112_0_gram207_run32 0 0 3 6 (-27005256174174) false = box12112_0_gram207_left := by decide +kernel

private def box12112_0_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram207_run32 0 0 3 6 (-27005256174174) true).map Grid.toRows)
private def box12112_0_gram207_right : Option (Grid 12) := box12112_0_gram207_rightRows.map Grid.ofRows
private theorem box12112_0_gram207_right_eq : splitChild? row12112Orientation.signs box12112_0_gram207_run32 0 0 3 6 (-27005256174174) true = box12112_0_gram207_right := by decide +kernel

private def box12112_0_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram207_left.bind (run row12112Orientation.signs 7 0x61a4a6b3a653b3726532a1326132))).map Grid.toRows)
private def box12112_0_gram208_run0 : Option (Grid 12) := box12112_0_gram208_run0Rows.map Grid.ofRows
private theorem box12112_0_gram208_run0_eq : (box12112_0_gram207_left.bind (run row12112Orientation.signs 7 0x61a4a6b3a653b3726532a1326132)) = box12112_0_gram208_run0 := by decide +kernel

private theorem box12112_0_gram208_run : box12112_0_gram207_left.bind (run row12112Orientation.signs 7 0x61a4a6b3a653b3726532a1326132) = box12112_0_gram208_run0 :=
  box12112_0_gram208_run0_eq

def box12112_0_gram208 : Tree 12 := .close 7 0x61a4a6b3a653b3726532a1326132
private theorem box12112_0_gram208_checked : box12112_0_gram208.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram207_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram208_run (by decide +kernel)

private def box12112_0_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram207_right.bind (run row12112Orientation.signs 6 0x61a4a6b3a6536532a1326132))).map Grid.toRows)
private def box12112_0_gram209_run0 : Option (Grid 12) := box12112_0_gram209_run0Rows.map Grid.ofRows
private theorem box12112_0_gram209_run0_eq : (box12112_0_gram207_right.bind (run row12112Orientation.signs 6 0x61a4a6b3a6536532a1326132)) = box12112_0_gram209_run0 := by decide +kernel

private theorem box12112_0_gram209_run : box12112_0_gram207_right.bind (run row12112Orientation.signs 6 0x61a4a6b3a6536532a1326132) = box12112_0_gram209_run0 :=
  box12112_0_gram209_run0_eq

def box12112_0_gram209 : Tree 12 := .close 6 0x61a4a6b3a6536532a1326132
private theorem box12112_0_gram209_checked : box12112_0_gram209.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram207_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram209_run (by decide +kernel)

def box12112_0_gram207 : Tree 12 := .split 56 0xa3b6b263a653a321a3b7a285a182b372a352a821a285b263b372a821a285b263a182b372a821a285b263a182b372a821a285b263b372a821a285b263a182b372a821a285b263b372a821a285b263b372a821b296a285b2639271a821a251a19472837183726391825182813251322130 3 6 (-27005256174174) box12112_0_gram208 box12112_0_gram209
private theorem box12112_0_gram207_checked : box12112_0_gram207.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram205_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram207_run box12112_0_gram207_left_eq box12112_0_gram207_right_eq box12112_0_gram208_checked box12112_0_gram209_checked

def box12112_0_gram205 : Tree 12 := .split 0 0x0 2 3 (63884709928526) box12112_0_gram206 box12112_0_gram207
private theorem box12112_0_gram205_checked : box12112_0_gram205.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram204_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram205_run box12112_0_gram205_left_eq box12112_0_gram205_right_eq box12112_0_gram206_checked box12112_0_gram207_checked

private def box12112_0_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram204_right.bind (run row12112Orientation.signs 32 0x619491849182618284214296928686b3b8736480b387b873b86380636082b387b873b863b38780636082b860b873b06380636082b37676839283b0738063608293628632708186528132))).map Grid.toRows)
private def box12112_0_gram210_run0 : Option (Grid 12) := box12112_0_gram210_run0Rows.map Grid.ofRows
private theorem box12112_0_gram210_run0_eq : (box12112_0_gram204_right.bind (run row12112Orientation.signs 32 0x619491849182618284214296928686b3b8736480b387b873b86380636082b387b873b863b38780636082b860b873b06380636082b37676839283b0738063608293628632708186528132)) = box12112_0_gram210_run0 := by decide +kernel

private def box12112_0_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram210_run0.bind (run row12112Orientation.signs 5 0x61949184918261828421))).map Grid.toRows)
private def box12112_0_gram210_run32 : Option (Grid 12) := box12112_0_gram210_run32Rows.map Grid.ofRows
private theorem box12112_0_gram210_run32_eq : (box12112_0_gram210_run0.bind (run row12112Orientation.signs 5 0x61949184918261828421)) = box12112_0_gram210_run32 := by decide +kernel

private theorem box12112_0_gram210_run : box12112_0_gram204_right.bind (run row12112Orientation.signs 37 0x619491849182618284214296928686b3b8736480b387b873b86380636082b387b873b863b38780636082b860b873b06380636082b37676839283b0738063608293628632708186528132) = box12112_0_gram210_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x619491849182618284214296928686b3b8736480b387b873b86380636082b387b873b863b38780636082b860b873b06380636082b37676839283b0738063608293628632708186528132 box12112_0_gram210_run0_eq (box12112_0_gram210_run32_eq)

def box12112_0_gram210 : Tree 12 := .close 37 0x619491849182618284214296928686b3b8736480b387b873b86380636082b387b873b863b38780636082b860b873b06380636082b37676839283b0738063608293628632708186528132
private theorem box12112_0_gram210_checked : box12112_0_gram210.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram204_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram210_run (by decide +kernel)

def box12112_0_gram204 : Tree 12 := .split 0 0x0 2 8 (-84995899205687) box12112_0_gram205 box12112_0_gram210
private theorem box12112_0_gram204_checked : box12112_0_gram204.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram203_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram204_run box12112_0_gram204_left_eq box12112_0_gram204_right_eq box12112_0_gram205_checked box12112_0_gram210_checked

private def box12112_0_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram203_right.bind (run row12112Orientation.signs 3 0x768386526532))).map Grid.toRows)
private def box12112_0_gram211_run0 : Option (Grid 12) := box12112_0_gram211_run0Rows.map Grid.ofRows
private theorem box12112_0_gram211_run0_eq : (box12112_0_gram203_right.bind (run row12112Orientation.signs 3 0x768386526532)) = box12112_0_gram211_run0 := by decide +kernel

private theorem box12112_0_gram211_run : box12112_0_gram203_right.bind (run row12112Orientation.signs 3 0x768386526532) = box12112_0_gram211_run0 :=
  box12112_0_gram211_run0_eq

private def box12112_0_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram211_run0 0 0 2 8 (-84995899205687) false).map Grid.toRows)
private def box12112_0_gram211_left : Option (Grid 12) := box12112_0_gram211_leftRows.map Grid.ofRows
private theorem box12112_0_gram211_left_eq : splitChild? row12112Orientation.signs box12112_0_gram211_run0 0 0 2 8 (-84995899205687) false = box12112_0_gram211_left := by decide +kernel

private def box12112_0_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram211_run0 0 0 2 8 (-84995899205687) true).map Grid.toRows)
private def box12112_0_gram211_right : Option (Grid 12) := box12112_0_gram211_rightRows.map Grid.ofRows
private theorem box12112_0_gram211_right_eq : splitChild? row12112Orientation.signs box12112_0_gram211_run0 0 0 2 8 (-84995899205687) true = box12112_0_gram211_right := by decide +kernel

private theorem box12112_0_gram212_run : box12112_0_gram211_left.bind (run row12112Orientation.signs 0 0x0) = box12112_0_gram211_left :=
  run_from_zero row12112Orientation.signs 0 box12112_0_gram211_left

private def box12112_0_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram211_left 0 0 2 3 (63884709928526) false).map Grid.toRows)
private def box12112_0_gram212_left : Option (Grid 12) := box12112_0_gram212_leftRows.map Grid.ofRows
private theorem box12112_0_gram212_left_eq : splitChild? row12112Orientation.signs box12112_0_gram211_left 0 0 2 3 (63884709928526) false = box12112_0_gram212_left := by decide +kernel

private def box12112_0_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram211_left 0 0 2 3 (63884709928526) true).map Grid.toRows)
private def box12112_0_gram212_right : Option (Grid 12) := box12112_0_gram212_rightRows.map Grid.ofRows
private theorem box12112_0_gram212_right_eq : splitChild? row12112Orientation.signs box12112_0_gram211_left 0 0 2 3 (63884709928526) true = box12112_0_gram212_right := by decide +kernel

private def box12112_0_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram212_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130))).map Grid.toRows)
private def box12112_0_gram213_run0 : Option (Grid 12) := box12112_0_gram213_run0Rows.map Grid.ofRows
private theorem box12112_0_gram213_run0_eq : (box12112_0_gram212_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130)) = box12112_0_gram213_run0 := by decide +kernel

private theorem box12112_0_gram213_run : box12112_0_gram212_left.bind (run row12112Orientation.signs 7 0x8194846191828632813261322130) = box12112_0_gram213_run0 :=
  box12112_0_gram213_run0_eq

def box12112_0_gram213 : Tree 12 := .close 7 0x8194846191828632813261322130
private theorem box12112_0_gram213_checked : box12112_0_gram213.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram212_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram213_run (by decide +kernel)

private def box12112_0_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram212_right.bind (run row12112Orientation.signs 30 0x21b772b6b1a5b273b563b372b321b1a5b563b263b372b263b372b17265327132b276a194768372837263538291825182b16286328132613251322130))).map Grid.toRows)
private def box12112_0_gram214_run0 : Option (Grid 12) := box12112_0_gram214_run0Rows.map Grid.ofRows
private theorem box12112_0_gram214_run0_eq : (box12112_0_gram212_right.bind (run row12112Orientation.signs 30 0x21b772b6b1a5b273b563b372b321b1a5b563b263b372b263b372b17265327132b276a194768372837263538291825182b16286328132613251322130)) = box12112_0_gram214_run0 := by decide +kernel

private theorem box12112_0_gram214_run : box12112_0_gram212_right.bind (run row12112Orientation.signs 30 0x21b772b6b1a5b273b563b372b321b1a5b563b263b372b263b372b17265327132b276a194768372837263538291825182b16286328132613251322130) = box12112_0_gram214_run0 :=
  box12112_0_gram214_run0_eq

def box12112_0_gram214 : Tree 12 := .close 30 0x21b772b6b1a5b273b563b372b321b1a5b563b263b372b263b372b17265327132b276a194768372837263538291825182b16286328132613251322130
private theorem box12112_0_gram214_checked : box12112_0_gram214.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram212_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram214_run (by decide +kernel)

def box12112_0_gram212 : Tree 12 := .split 0 0x0 2 3 (63884709928526) box12112_0_gram213 box12112_0_gram214
private theorem box12112_0_gram212_checked : box12112_0_gram212.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram211_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram212_run box12112_0_gram212_left_eq box12112_0_gram212_right_eq box12112_0_gram213_checked box12112_0_gram214_checked

private def box12112_0_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram211_right.bind (run row12112Orientation.signs 18 0x619491848461648061808063918260826132816380636182608286328063608286528132))).map Grid.toRows)
private def box12112_0_gram215_run0 : Option (Grid 12) := box12112_0_gram215_run0Rows.map Grid.ofRows
private theorem box12112_0_gram215_run0_eq : (box12112_0_gram211_right.bind (run row12112Orientation.signs 18 0x619491848461648061808063918260826132816380636182608286328063608286528132)) = box12112_0_gram215_run0 := by decide +kernel

private theorem box12112_0_gram215_run : box12112_0_gram211_right.bind (run row12112Orientation.signs 18 0x619491848461648061808063918260826132816380636182608286328063608286528132) = box12112_0_gram215_run0 :=
  box12112_0_gram215_run0_eq

def box12112_0_gram215 : Tree 12 := .close 18 0x619491848461648061808063918260826132816380636182608286328063608286528132
private theorem box12112_0_gram215_checked : box12112_0_gram215.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram211_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram215_run (by decide +kernel)

def box12112_0_gram211 : Tree 12 := .split 3 0x768386526532 2 8 (-84995899205687) box12112_0_gram212 box12112_0_gram215
private theorem box12112_0_gram211_checked : box12112_0_gram211.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram203_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram211_run box12112_0_gram211_left_eq box12112_0_gram211_right_eq box12112_0_gram212_checked box12112_0_gram215_checked

def box12112_0_gram203 : Tree 12 := .split 7 0x9271421072835162865261322130 3 6 (-14848526844376) box12112_0_gram204 box12112_0_gram211
private theorem box12112_0_gram203_checked : box12112_0_gram203.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram199_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram203_run box12112_0_gram203_left_eq box12112_0_gram203_right_eq box12112_0_gram204_checked box12112_0_gram211_checked

def box12112_0_gram199 : Tree 12 := .split 1 0x7285 2 3 (47126432643654) box12112_0_gram200 box12112_0_gram203
private theorem box12112_0_gram199_checked : box12112_0_gram199.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram198_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram199_run box12112_0_gram199_left_eq box12112_0_gram199_right_eq box12112_0_gram200_checked box12112_0_gram203_checked

private def box12112_0_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram198_right.bind (run row12112Orientation.signs 14 0x61949182618281326480213092863286826380636082863263828652))).map Grid.toRows)
private def box12112_0_gram216_run0 : Option (Grid 12) := box12112_0_gram216_run0Rows.map Grid.ofRows
private theorem box12112_0_gram216_run0_eq : (box12112_0_gram198_right.bind (run row12112Orientation.signs 14 0x61949182618281326480213092863286826380636082863263828652)) = box12112_0_gram216_run0 := by decide +kernel

private theorem box12112_0_gram216_run : box12112_0_gram198_right.bind (run row12112Orientation.signs 14 0x61949182618281326480213092863286826380636082863263828652) = box12112_0_gram216_run0 :=
  box12112_0_gram216_run0_eq

def box12112_0_gram216 : Tree 12 := .close 14 0x61949182618281326480213092863286826380636082863263828652
private theorem box12112_0_gram216_checked : box12112_0_gram216.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram198_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram216_run (by decide +kernel)

def box12112_0_gram198 : Tree 12 := .split 2 0x65326130 2 8 (-61200558828428) box12112_0_gram199 box12112_0_gram216
private theorem box12112_0_gram198_checked : box12112_0_gram198.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram168_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram198_run box12112_0_gram198_left_eq box12112_0_gram198_right_eq box12112_0_gram199_checked box12112_0_gram216_checked

def box12112_0_gram168 : Tree 12 := .split 1 0x6032 3 6 (-39161985503971) box12112_0_gram169 box12112_0_gram198
theorem box12112_0_gram168_checked : box12112_0_gram168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram167_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram168_run box12112_0_gram168_left_eq box12112_0_gram168_right_eq box12112_0_gram169_checked box12112_0_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
