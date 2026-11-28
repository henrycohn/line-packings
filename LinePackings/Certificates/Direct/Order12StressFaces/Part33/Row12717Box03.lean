module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12717_3_start : Option (Grid 12) := box12717_3_startRows.map Grid.ofRows
private theorem box12717_3_start_eq : (some (angleStart row12717Pattern row12717Cuts (204896190859312, 205265626766245))) = box12717_3_start := by decide +kernel

private def box12717_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_3_start.bind (run row12717Orientation.signs 12 0x72a13210213032102130321061a743955394b49395432130))).map Grid.toRows)
private def box12717_3_gram0_run0 : Option (Grid 12) := box12717_3_gram0_run0Rows.map Grid.ofRows
private theorem box12717_3_gram0_run0_eq : (box12717_3_start.bind (run row12717Orientation.signs 12 0x72a13210213032102130321061a743955394b49395432130)) = box12717_3_gram0_run0 := by decide +kernel

private theorem box12717_3_gram0_run : box12717_3_start.bind (run row12717Orientation.signs 12 0x72a13210213032102130321061a743955394b49395432130) = box12717_3_gram0_run0 :=
  box12717_3_gram0_run0_eq

private def box12717_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_3_gram0_run0 0 0 3 10 (-113378073571005) false).map Grid.toRows)
private def box12717_3_gram0_left : Option (Grid 12) := box12717_3_gram0_leftRows.map Grid.ofRows
private theorem box12717_3_gram0_left_eq : splitChild? row12717Orientation.signs box12717_3_gram0_run0 0 0 3 10 (-113378073571005) false = box12717_3_gram0_left := by decide +kernel

private def box12717_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_3_gram0_run0 0 0 3 10 (-113378073571005) true).map Grid.toRows)
private def box12717_3_gram0_right : Option (Grid 12) := box12717_3_gram0_rightRows.map Grid.ofRows
private theorem box12717_3_gram0_right_eq : splitChild? row12717Orientation.signs box12717_3_gram0_run0 0 0 3 10 (-113378073571005) true = box12717_3_gram0_right := by decide +kernel

private theorem box12717_3_gram1_run : box12717_3_gram0_left.bind (run row12717Orientation.signs 0 0x0) = box12717_3_gram0_left :=
  run_from_zero row12717Orientation.signs 0 box12717_3_gram0_left

private def box12717_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_3_gram0_left 0 0 3 4 (63702016084183) false).map Grid.toRows)
private def box12717_3_gram1_left : Option (Grid 12) := box12717_3_gram1_leftRows.map Grid.ofRows
private theorem box12717_3_gram1_left_eq : splitChild? row12717Orientation.signs box12717_3_gram0_left 0 0 3 4 (63702016084183) false = box12717_3_gram1_left := by decide +kernel

private def box12717_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_3_gram0_left 0 0 3 4 (63702016084183) true).map Grid.toRows)
private def box12717_3_gram1_right : Option (Grid 12) := box12717_3_gram1_rightRows.map Grid.ofRows
private theorem box12717_3_gram1_right_eq : splitChild? row12717Orientation.signs box12717_3_gram0_left 0 0 3 4 (63702016084183) true = box12717_3_gram1_right := by decide +kernel

private def box12717_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_3_gram1_left.bind (run row12717Orientation.signs 6 0xb498b3989843914381434031))).map Grid.toRows)
private def box12717_3_gram2_run0 : Option (Grid 12) := box12717_3_gram2_run0Rows.map Grid.ofRows
private theorem box12717_3_gram2_run0_eq : (box12717_3_gram1_left.bind (run row12717Orientation.signs 6 0xb498b3989843914381434031)) = box12717_3_gram2_run0 := by decide +kernel

private theorem box12717_3_gram2_run : box12717_3_gram1_left.bind (run row12717Orientation.signs 6 0xb498b3989843914381434031) = box12717_3_gram2_run0 :=
  box12717_3_gram2_run0_eq

private def box12717_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_3_gram2_run0 0 0 3 10 (-159321850168625) false).map Grid.toRows)
private def box12717_3_gram2_left : Option (Grid 12) := box12717_3_gram2_leftRows.map Grid.ofRows
private theorem box12717_3_gram2_left_eq : splitChild? row12717Orientation.signs box12717_3_gram2_run0 0 0 3 10 (-159321850168625) false = box12717_3_gram2_left := by decide +kernel

private def box12717_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_3_gram2_run0 0 0 3 10 (-159321850168625) true).map Grid.toRows)
private def box12717_3_gram2_right : Option (Grid 12) := box12717_3_gram2_rightRows.map Grid.ofRows
private theorem box12717_3_gram2_right_eq : splitChild? row12717Orientation.signs box12717_3_gram2_run0 0 0 3 10 (-159321850168625) true = box12717_3_gram2_right := by decide +kernel

private def box12717_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_3_gram2_left.bind (run row12717Orientation.signs 31 0x639493646493964363a164306320321064b961a2603296a164712130321021a661a260a221a06120a07360a2708161a771838173a073708187a3a843a043))).map Grid.toRows)
private def box12717_3_gram3_run0 : Option (Grid 12) := box12717_3_gram3_run0Rows.map Grid.ofRows
private theorem box12717_3_gram3_run0_eq : (box12717_3_gram2_left.bind (run row12717Orientation.signs 31 0x639493646493964363a164306320321064b961a2603296a164712130321021a661a260a221a06120a07360a2708161a771838173a073708187a3a843a043)) = box12717_3_gram3_run0 := by decide +kernel

private theorem box12717_3_gram3_run : box12717_3_gram2_left.bind (run row12717Orientation.signs 31 0x639493646493964363a164306320321064b961a2603296a164712130321021a661a260a221a06120a07360a2708161a771838173a073708187a3a843a043) = box12717_3_gram3_run0 :=
  box12717_3_gram3_run0_eq

def box12717_3_gram3 : Tree 12 := .close 31 0x639493646493964363a164306320321064b961a2603296a164712130321021a661a260a221a06120a07360a2708161a771838173a073708187a3a843a043
private theorem box12717_3_gram3_checked : box12717_3_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12717_3_gram3_run (by decide +kernel)

private def box12717_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_3_gram2_right.bind (run row12717Orientation.signs 21 0x64306320321064b963a721a696a16471612060a221a0a073a054b493709350939043903193a7a954a953))).map Grid.toRows)
private def box12717_3_gram4_run0 : Option (Grid 12) := box12717_3_gram4_run0Rows.map Grid.ofRows
private theorem box12717_3_gram4_run0_eq : (box12717_3_gram2_right.bind (run row12717Orientation.signs 21 0x64306320321064b963a721a696a16471612060a221a0a073a054b493709350939043903193a7a954a953)) = box12717_3_gram4_run0 := by decide +kernel

private theorem box12717_3_gram4_run : box12717_3_gram2_right.bind (run row12717Orientation.signs 21 0x64306320321064b963a721a696a16471612060a221a0a073a054b493709350939043903193a7a954a953) = box12717_3_gram4_run0 :=
  box12717_3_gram4_run0_eq

def box12717_3_gram4 : Tree 12 := .close 21 0x64306320321064b963a721a696a16471612060a221a0a073a054b493709350939043903193a7a954a953
private theorem box12717_3_gram4_checked : box12717_3_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box12717_3_gram4_run (by decide +kernel)

def box12717_3_gram2 : Tree 12 := .split 6 0xb498b3989843914381434031 3 10 (-159321850168625) box12717_3_gram3 box12717_3_gram4
private theorem box12717_3_gram2_checked : box12717_3_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12717_3_gram2_run box12717_3_gram2_left_eq box12717_3_gram2_right_eq box12717_3_gram3_checked box12717_3_gram4_checked

private def box12717_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_3_gram1_right.bind (run row12717Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12717_3_gram5_run0 : Option (Grid 12) := box12717_3_gram5_run0Rows.map Grid.ofRows
private theorem box12717_3_gram5_run0_eq : (box12717_3_gram1_right.bind (run row12717Orientation.signs 2 0x43204031)) = box12717_3_gram5_run0 := by decide +kernel

private theorem box12717_3_gram5_run : box12717_3_gram1_right.bind (run row12717Orientation.signs 2 0x43204031) = box12717_3_gram5_run0 :=
  box12717_3_gram5_run0_eq

def box12717_3_gram5 : Tree 12 := .close 2 0x43204031
private theorem box12717_3_gram5_checked : box12717_3_gram5.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box12717_3_gram5_run (by decide +kernel)

def box12717_3_gram1 : Tree 12 := .split 0 0x0 3 4 (63702016084183) box12717_3_gram2 box12717_3_gram5
private theorem box12717_3_gram1_checked : box12717_3_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_3_gram1_run box12717_3_gram1_left_eq box12717_3_gram1_right_eq box12717_3_gram2_checked box12717_3_gram5_checked

private def box12717_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_3_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7))).map Grid.toRows)
private def box12717_3_gram6_run0 : Option (Grid 12) := box12717_3_gram6_run0Rows.map Grid.ofRows
private theorem box12717_3_gram6_run0_eq : (box12717_3_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7)) = box12717_3_gram6_run0 := by decide +kernel

private theorem box12717_3_gram6_run : box12717_3_gram0_right.bind (run row12717Orientation.signs 4 0x3120327663a263a7) = box12717_3_gram6_run0 :=
  box12717_3_gram6_run0_eq

def box12717_3_gram6 : Tree 12 := .close 4 0x3120327663a263a7
private theorem box12717_3_gram6_checked : box12717_3_gram6.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_3_gram6_run (by decide +kernel)

def box12717_3_gram0 : Tree 12 := .split 12 0x72a13210213032102130321061a743955394b49395432130 3 10 (-113378073571005) box12717_3_gram1 box12717_3_gram6
private theorem box12717_3_gram0_checked : box12717_3_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_3_start = true :=
  Tree.checkToFrom_split_eq box12717_3_gram0_run box12717_3_gram0_left_eq box12717_3_gram0_right_eq box12717_3_gram1_checked box12717_3_gram6_checked

def box12717_3 : CoherenceTree 12 := .box box12717_3_gram0

theorem box12717_3_checked : box12717_3.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12717_3_gram0)
    box12717_3_start_eq box12717_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
