module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram381_right.bind (run row12112Orientation.signs 9 0x421032102130321021303210213032102130))).map Grid.toRows)
private def box12112_29_gram643_run0 : Option (Grid 12) := box12112_29_gram643_run0Rows.map Grid.ofRows
private theorem box12112_29_gram643_run0_eq : (box12112_29_gram381_right.bind (run row12112Orientation.signs 9 0x421032102130321021303210213032102130)) = box12112_29_gram643_run0 := by decide +kernel

private theorem box12112_29_gram643_run : box12112_29_gram381_right.bind (run row12112Orientation.signs 9 0x421032102130321021303210213032102130) = box12112_29_gram643_run0 :=
  box12112_29_gram643_run0_eq

private def box12112_29_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram643_run0 0 0 3 6 (-25554270586845) false).map Grid.toRows)
private def box12112_29_gram643_left : Option (Grid 12) := box12112_29_gram643_leftRows.map Grid.ofRows
private theorem box12112_29_gram643_left_eq : splitChild? row12112Orientation.signs box12112_29_gram643_run0 0 0 3 6 (-25554270586845) false = box12112_29_gram643_left := by decide +kernel

private def box12112_29_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram643_run0 0 0 3 6 (-25554270586845) true).map Grid.toRows)
private def box12112_29_gram643_right : Option (Grid 12) := box12112_29_gram643_rightRows.map Grid.ofRows
private theorem box12112_29_gram643_right_eq : splitChild? row12112Orientation.signs box12112_29_gram643_run0 0 0 3 6 (-25554270586845) true = box12112_29_gram643_right := by decide +kernel

private theorem box12112_29_gram644_run : box12112_29_gram643_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram643_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram643_left

private def box12112_29_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram643_left 0 0 2 8 (-74327698933507) false).map Grid.toRows)
private def box12112_29_gram644_left : Option (Grid 12) := box12112_29_gram644_leftRows.map Grid.ofRows
private theorem box12112_29_gram644_left_eq : splitChild? row12112Orientation.signs box12112_29_gram643_left 0 0 2 8 (-74327698933507) false = box12112_29_gram644_left := by decide +kernel

private def box12112_29_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram643_left 0 0 2 8 (-74327698933507) true).map Grid.toRows)
private def box12112_29_gram644_right : Option (Grid 12) := box12112_29_gram644_rightRows.map Grid.ofRows
private theorem box12112_29_gram644_right_eq : splitChild? row12112Orientation.signs box12112_29_gram643_left 0 0 2 8 (-74327698933507) true = box12112_29_gram644_right := by decide +kernel

private def box12112_29_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram644_left.bind (run row12112Orientation.signs 3 0x927172838632))).map Grid.toRows)
private def box12112_29_gram645_run0 : Option (Grid 12) := box12112_29_gram645_run0Rows.map Grid.ofRows
private theorem box12112_29_gram645_run0_eq : (box12112_29_gram644_left.bind (run row12112Orientation.signs 3 0x927172838632)) = box12112_29_gram645_run0 := by decide +kernel

private theorem box12112_29_gram645_run : box12112_29_gram644_left.bind (run row12112Orientation.signs 3 0x927172838632) = box12112_29_gram645_run0 :=
  box12112_29_gram645_run0_eq

private def box12112_29_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram645_run0 0 0 3 6 (-49022189900773) false).map Grid.toRows)
private def box12112_29_gram645_left : Option (Grid 12) := box12112_29_gram645_leftRows.map Grid.ofRows
private theorem box12112_29_gram645_left_eq : splitChild? row12112Orientation.signs box12112_29_gram645_run0 0 0 3 6 (-49022189900773) false = box12112_29_gram645_left := by decide +kernel

private def box12112_29_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram645_run0 0 0 3 6 (-49022189900773) true).map Grid.toRows)
private def box12112_29_gram645_right : Option (Grid 12) := box12112_29_gram645_rightRows.map Grid.ofRows
private theorem box12112_29_gram645_right_eq : splitChild? row12112Orientation.signs box12112_29_gram645_run0 0 0 3 6 (-49022189900773) true = box12112_29_gram645_right := by decide +kernel

private def box12112_29_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram645_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_29_gram646_run0 : Option (Grid 12) := box12112_29_gram646_run0Rows.map Grid.ofRows
private theorem box12112_29_gram646_run0_eq : (box12112_29_gram645_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_29_gram646_run0 := by decide +kernel

private theorem box12112_29_gram646_run : box12112_29_gram645_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_29_gram646_run0 :=
  box12112_29_gram646_run0_eq

def box12112_29_gram646 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_29_gram646_checked : box12112_29_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram645_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram646_run (by decide +kernel)

private def box12112_29_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram645_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_29_gram647_run0 : Option (Grid 12) := box12112_29_gram647_run0Rows.map Grid.ofRows
private theorem box12112_29_gram647_run0_eq : (box12112_29_gram645_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_29_gram647_run0 := by decide +kernel

private theorem box12112_29_gram647_run : box12112_29_gram645_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_29_gram647_run0 :=
  box12112_29_gram647_run0_eq

private def box12112_29_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram647_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram647_left : Option (Grid 12) := box12112_29_gram647_leftRows.map Grid.ofRows
private theorem box12112_29_gram647_left_eq : splitChild? row12112Orientation.signs box12112_29_gram647_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram647_left := by decide +kernel

private def box12112_29_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram647_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram647_right : Option (Grid 12) := box12112_29_gram647_rightRows.map Grid.ofRows
private theorem box12112_29_gram647_right_eq : splitChild? row12112Orientation.signs box12112_29_gram647_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram647_right := by decide +kernel

private def box12112_29_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram647_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_29_gram648_run0 : Option (Grid 12) := box12112_29_gram648_run0Rows.map Grid.ofRows
private theorem box12112_29_gram648_run0_eq : (box12112_29_gram647_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_29_gram648_run0 := by decide +kernel

private theorem box12112_29_gram648_run : box12112_29_gram647_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_29_gram648_run0 :=
  box12112_29_gram648_run0_eq

def box12112_29_gram648 : Tree 12 := .close 2 0x82968632
private theorem box12112_29_gram648_checked : box12112_29_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram647_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram648_run (by decide +kernel)

private def box12112_29_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram647_right.bind (run row12112Orientation.signs 7 0x9271918393629271917292868132))).map Grid.toRows)
private def box12112_29_gram649_run0 : Option (Grid 12) := box12112_29_gram649_run0Rows.map Grid.ofRows
private theorem box12112_29_gram649_run0_eq : (box12112_29_gram647_right.bind (run row12112Orientation.signs 7 0x9271918393629271917292868132)) = box12112_29_gram649_run0 := by decide +kernel

private theorem box12112_29_gram649_run : box12112_29_gram647_right.bind (run row12112Orientation.signs 7 0x9271918393629271917292868132) = box12112_29_gram649_run0 :=
  box12112_29_gram649_run0_eq

private def box12112_29_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram649_run0 0 0 3 6 (-37288230243809) false).map Grid.toRows)
private def box12112_29_gram649_left : Option (Grid 12) := box12112_29_gram649_leftRows.map Grid.ofRows
private theorem box12112_29_gram649_left_eq : splitChild? row12112Orientation.signs box12112_29_gram649_run0 0 0 3 6 (-37288230243809) false = box12112_29_gram649_left := by decide +kernel

private def box12112_29_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram649_run0 0 0 3 6 (-37288230243809) true).map Grid.toRows)
private def box12112_29_gram649_right : Option (Grid 12) := box12112_29_gram649_rightRows.map Grid.ofRows
private theorem box12112_29_gram649_right_eq : splitChild? row12112Orientation.signs box12112_29_gram649_run0 0 0 3 6 (-37288230243809) true = box12112_29_gram649_right := by decide +kernel

private def box12112_29_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram649_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_29_gram650_run0 : Option (Grid 12) := box12112_29_gram650_run0Rows.map Grid.ofRows
private theorem box12112_29_gram650_run0_eq : (box12112_29_gram649_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_29_gram650_run0 := by decide +kernel

private theorem box12112_29_gram650_run : box12112_29_gram649_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_29_gram650_run0 :=
  box12112_29_gram650_run0_eq

def box12112_29_gram650 : Tree 12 := .close 2 0x82968632
private theorem box12112_29_gram650_checked : box12112_29_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram650_run (by decide +kernel)

private def box12112_29_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram649_right.bind (run row12112Orientation.signs 22 0x8296928595829562863292718296928672838632927182969183936271329271928691838673726393626532))).map Grid.toRows)
private def box12112_29_gram651_run0 : Option (Grid 12) := box12112_29_gram651_run0Rows.map Grid.ofRows
private theorem box12112_29_gram651_run0_eq : (box12112_29_gram649_right.bind (run row12112Orientation.signs 22 0x8296928595829562863292718296928672838632927182969183936271329271928691838673726393626532)) = box12112_29_gram651_run0 := by decide +kernel

private theorem box12112_29_gram651_run : box12112_29_gram649_right.bind (run row12112Orientation.signs 22 0x8296928595829562863292718296928672838632927182969183936271329271928691838673726393626532) = box12112_29_gram651_run0 :=
  box12112_29_gram651_run0_eq

def box12112_29_gram651 : Tree 12 := .close 22 0x8296928595829562863292718296928672838632927182969183936271329271928691838673726393626532
private theorem box12112_29_gram651_checked : box12112_29_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram649_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram651_run (by decide +kernel)

def box12112_29_gram649 : Tree 12 := .split 7 0x9271918393629271917292868132 3 6 (-37288230243809) box12112_29_gram650 box12112_29_gram651
private theorem box12112_29_gram649_checked : box12112_29_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram647_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram649_run box12112_29_gram649_left_eq box12112_29_gram649_right_eq box12112_29_gram650_checked box12112_29_gram651_checked

def box12112_29_gram647 : Tree 12 := .split 2 0x86737263 2 8 (-96827986068340) box12112_29_gram648 box12112_29_gram649
private theorem box12112_29_gram647_checked : box12112_29_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram645_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram647_run box12112_29_gram647_left_eq box12112_29_gram647_right_eq box12112_29_gram648_checked box12112_29_gram649_checked

def box12112_29_gram645 : Tree 12 := .split 3 0x927172838632 3 6 (-49022189900773) box12112_29_gram646 box12112_29_gram647
private theorem box12112_29_gram645_checked : box12112_29_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram644_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram645_run box12112_29_gram645_left_eq box12112_29_gram645_right_eq box12112_29_gram646_checked box12112_29_gram647_checked

private def box12112_29_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram644_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_29_gram652_run0 : Option (Grid 12) := box12112_29_gram652_run0Rows.map Grid.ofRows
private theorem box12112_29_gram652_run0_eq : (box12112_29_gram644_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_29_gram652_run0 := by decide +kernel

private theorem box12112_29_gram652_run : box12112_29_gram644_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_29_gram652_run0 :=
  box12112_29_gram652_run0_eq

def box12112_29_gram652 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_29_gram652_checked : box12112_29_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram644_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram652_run (by decide +kernel)

def box12112_29_gram644 : Tree 12 := .split 0 0x0 2 8 (-74327698933507) box12112_29_gram645 box12112_29_gram652
private theorem box12112_29_gram644_checked : box12112_29_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram643_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram644_run box12112_29_gram644_left_eq box12112_29_gram644_right_eq box12112_29_gram645_checked box12112_29_gram652_checked

private def box12112_29_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram643_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_29_gram653_run0 : Option (Grid 12) := box12112_29_gram653_run0Rows.map Grid.ofRows
private theorem box12112_29_gram653_run0_eq : (box12112_29_gram643_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_29_gram653_run0 := by decide +kernel

private theorem box12112_29_gram653_run : box12112_29_gram643_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_29_gram653_run0 :=
  box12112_29_gram653_run0_eq

private def box12112_29_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram653_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
private def box12112_29_gram653_left : Option (Grid 12) := box12112_29_gram653_leftRows.map Grid.ofRows
private theorem box12112_29_gram653_left_eq : splitChild? row12112Orientation.signs box12112_29_gram653_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram653_left := by decide +kernel

private def box12112_29_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram653_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
private def box12112_29_gram653_right : Option (Grid 12) := box12112_29_gram653_rightRows.map Grid.ofRows
private theorem box12112_29_gram653_right_eq : splitChild? row12112Orientation.signs box12112_29_gram653_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram653_right := by decide +kernel

private def box12112_29_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram653_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_29_gram654_run0 : Option (Grid 12) := box12112_29_gram654_run0Rows.map Grid.ofRows
private theorem box12112_29_gram654_run0_eq : (box12112_29_gram653_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_29_gram654_run0 := by decide +kernel

private theorem box12112_29_gram654_run : box12112_29_gram653_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_29_gram654_run0 :=
  box12112_29_gram654_run0_eq

private def box12112_29_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram654_run0 0 0 3 6 (-2086351272918) false).map Grid.toRows)
private def box12112_29_gram654_left : Option (Grid 12) := box12112_29_gram654_leftRows.map Grid.ofRows
private theorem box12112_29_gram654_left_eq : splitChild? row12112Orientation.signs box12112_29_gram654_run0 0 0 3 6 (-2086351272918) false = box12112_29_gram654_left := by decide +kernel

private def box12112_29_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram654_run0 0 0 3 6 (-2086351272918) true).map Grid.toRows)
private def box12112_29_gram654_right : Option (Grid 12) := box12112_29_gram654_rightRows.map Grid.ofRows
private theorem box12112_29_gram654_right_eq : splitChild? row12112Orientation.signs box12112_29_gram654_run0 0 0 3 6 (-2086351272918) true = box12112_29_gram654_right := by decide +kernel

private def box12112_29_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram654_left.bind (run row12112Orientation.signs 4 0x8673726350636532))).map Grid.toRows)
private def box12112_29_gram655_run0 : Option (Grid 12) := box12112_29_gram655_run0Rows.map Grid.ofRows
private theorem box12112_29_gram655_run0_eq : (box12112_29_gram654_left.bind (run row12112Orientation.signs 4 0x8673726350636532)) = box12112_29_gram655_run0 := by decide +kernel

private theorem box12112_29_gram655_run : box12112_29_gram654_left.bind (run row12112Orientation.signs 4 0x8673726350636532) = box12112_29_gram655_run0 :=
  box12112_29_gram655_run0_eq

private def box12112_29_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram655_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram655_left : Option (Grid 12) := box12112_29_gram655_leftRows.map Grid.ofRows
private theorem box12112_29_gram655_left_eq : splitChild? row12112Orientation.signs box12112_29_gram655_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram655_left := by decide +kernel

private def box12112_29_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram655_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram655_right : Option (Grid 12) := box12112_29_gram655_rightRows.map Grid.ofRows
private theorem box12112_29_gram655_right_eq : splitChild? row12112Orientation.signs box12112_29_gram655_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram655_right := by decide +kernel

private def box12112_29_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram655_left.bind (run row12112Orientation.signs 8 0x92869285869295629271928672838632))).map Grid.toRows)
private def box12112_29_gram656_run0 : Option (Grid 12) := box12112_29_gram656_run0Rows.map Grid.ofRows
private theorem box12112_29_gram656_run0_eq : (box12112_29_gram655_left.bind (run row12112Orientation.signs 8 0x92869285869295629271928672838632)) = box12112_29_gram656_run0 := by decide +kernel

private theorem box12112_29_gram656_run : box12112_29_gram655_left.bind (run row12112Orientation.signs 8 0x92869285869295629271928672838632) = box12112_29_gram656_run0 :=
  box12112_29_gram656_run0_eq

def box12112_29_gram656 : Tree 12 := .close 8 0x92869285869295629271928672838632
private theorem box12112_29_gram656_checked : box12112_29_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram655_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram656_run (by decide +kernel)

private def box12112_29_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram655_right.bind (run row12112Orientation.signs 1 0x8132))).map Grid.toRows)
private def box12112_29_gram657_run0 : Option (Grid 12) := box12112_29_gram657_run0Rows.map Grid.ofRows
private theorem box12112_29_gram657_run0_eq : (box12112_29_gram655_right.bind (run row12112Orientation.signs 1 0x8132)) = box12112_29_gram657_run0 := by decide +kernel

private theorem box12112_29_gram657_run : box12112_29_gram655_right.bind (run row12112Orientation.signs 1 0x8132) = box12112_29_gram657_run0 :=
  box12112_29_gram657_run0_eq

private def box12112_29_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram657_run0 0 0 3 6 (-13820310929882) false).map Grid.toRows)
private def box12112_29_gram657_left : Option (Grid 12) := box12112_29_gram657_leftRows.map Grid.ofRows
private theorem box12112_29_gram657_left_eq : splitChild? row12112Orientation.signs box12112_29_gram657_run0 0 0 3 6 (-13820310929882) false = box12112_29_gram657_left := by decide +kernel

private def box12112_29_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram657_run0 0 0 3 6 (-13820310929882) true).map Grid.toRows)
private def box12112_29_gram657_right : Option (Grid 12) := box12112_29_gram657_rightRows.map Grid.ofRows
private theorem box12112_29_gram657_right_eq : splitChild? row12112Orientation.signs box12112_29_gram657_run0 0 0 3 6 (-13820310929882) true = box12112_29_gram657_right := by decide +kernel

private def box12112_29_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram657_left.bind (run row12112Orientation.signs 9 0x918393629271706361307683867386326032))).map Grid.toRows)
private def box12112_29_gram658_run0 : Option (Grid 12) := box12112_29_gram658_run0Rows.map Grid.ofRows
private theorem box12112_29_gram658_run0_eq : (box12112_29_gram657_left.bind (run row12112Orientation.signs 9 0x918393629271706361307683867386326032)) = box12112_29_gram658_run0 := by decide +kernel

private theorem box12112_29_gram658_run : box12112_29_gram657_left.bind (run row12112Orientation.signs 9 0x918393629271706361307683867386326032) = box12112_29_gram658_run0 :=
  box12112_29_gram658_run0_eq

private def box12112_29_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram658_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram658_left : Option (Grid 12) := box12112_29_gram658_leftRows.map Grid.ofRows
private theorem box12112_29_gram658_left_eq : splitChild? row12112Orientation.signs box12112_29_gram658_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram658_left := by decide +kernel

private def box12112_29_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram658_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram658_right : Option (Grid 12) := box12112_29_gram658_rightRows.map Grid.ofRows
private theorem box12112_29_gram658_right_eq : splitChild? row12112Orientation.signs box12112_29_gram658_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram658_right := by decide +kernel

private def box12112_29_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram658_left.bind (run row12112Orientation.signs 12 0x819691838163869293829362927192867283918386328132))).map Grid.toRows)
private def box12112_29_gram659_run0 : Option (Grid 12) := box12112_29_gram659_run0Rows.map Grid.ofRows
private theorem box12112_29_gram659_run0_eq : (box12112_29_gram658_left.bind (run row12112Orientation.signs 12 0x819691838163869293829362927192867283918386328132)) = box12112_29_gram659_run0 := by decide +kernel

private theorem box12112_29_gram659_run : box12112_29_gram658_left.bind (run row12112Orientation.signs 12 0x819691838163869293829362927192867283918386328132) = box12112_29_gram659_run0 :=
  box12112_29_gram659_run0_eq

def box12112_29_gram659 : Tree 12 := .close 12 0x819691838163869293829362927192867283918386328132
private theorem box12112_29_gram659_checked : box12112_29_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram658_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram659_run (by decide +kernel)

private def box12112_29_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram658_right.bind (run row12112Orientation.signs 16 0x6194648384539182432186904310906290719021402192864285718381328032))).map Grid.toRows)
private def box12112_29_gram660_run0 : Option (Grid 12) := box12112_29_gram660_run0Rows.map Grid.ofRows
private theorem box12112_29_gram660_run0_eq : (box12112_29_gram658_right.bind (run row12112Orientation.signs 16 0x6194648384539182432186904310906290719021402192864285718381328032)) = box12112_29_gram660_run0 := by decide +kernel

private theorem box12112_29_gram660_run : box12112_29_gram658_right.bind (run row12112Orientation.signs 16 0x6194648384539182432186904310906290719021402192864285718381328032) = box12112_29_gram660_run0 :=
  box12112_29_gram660_run0_eq

def box12112_29_gram660 : Tree 12 := .close 16 0x6194648384539182432186904310906290719021402192864285718381328032
private theorem box12112_29_gram660_checked : box12112_29_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram658_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram660_run (by decide +kernel)

def box12112_29_gram658 : Tree 12 := .split 9 0x918393629271706361307683867386326032 2 8 (-85577842500924) box12112_29_gram659 box12112_29_gram660
private theorem box12112_29_gram658_checked : box12112_29_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram658_run box12112_29_gram658_left_eq box12112_29_gram658_right_eq box12112_29_gram659_checked box12112_29_gram660_checked

private def box12112_29_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram657_right.bind (run row12112Orientation.signs 7 0x9183936292718673613260326130))).map Grid.toRows)
private def box12112_29_gram661_run0 : Option (Grid 12) := box12112_29_gram661_run0Rows.map Grid.ofRows
private theorem box12112_29_gram661_run0_eq : (box12112_29_gram657_right.bind (run row12112Orientation.signs 7 0x9183936292718673613260326130)) = box12112_29_gram661_run0 := by decide +kernel

private theorem box12112_29_gram661_run : box12112_29_gram657_right.bind (run row12112Orientation.signs 7 0x9183936292718673613260326130) = box12112_29_gram661_run0 :=
  box12112_29_gram661_run0_eq

private def box12112_29_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram661_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram661_left : Option (Grid 12) := box12112_29_gram661_leftRows.map Grid.ofRows
private theorem box12112_29_gram661_left_eq : splitChild? row12112Orientation.signs box12112_29_gram661_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram661_left := by decide +kernel

private def box12112_29_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram661_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram661_right : Option (Grid 12) := box12112_29_gram661_rightRows.map Grid.ofRows
private theorem box12112_29_gram661_right_eq : splitChild? row12112Orientation.signs box12112_29_gram661_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram661_right := by decide +kernel

private def box12112_29_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram661_left.bind (run row12112Orientation.signs 32 0x6310619860988096908691838163806386929382936290529271907192869183718381638690936292719071903191837063936292719286768372839183508286328132))).map Grid.toRows)
private def box12112_29_gram662_run0 : Option (Grid 12) := box12112_29_gram662_run0Rows.map Grid.ofRows
private theorem box12112_29_gram662_run0_eq : (box12112_29_gram661_left.bind (run row12112Orientation.signs 32 0x6310619860988096908691838163806386929382936290529271907192869183718381638690936292719071903191837063936292719286768372839183508286328132)) = box12112_29_gram662_run0 := by decide +kernel

private def box12112_29_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram662_run0.bind (run row12112Orientation.signs 2 0x63106198))).map Grid.toRows)
private def box12112_29_gram662_run32 : Option (Grid 12) := box12112_29_gram662_run32Rows.map Grid.ofRows
private theorem box12112_29_gram662_run32_eq : (box12112_29_gram662_run0.bind (run row12112Orientation.signs 2 0x63106198)) = box12112_29_gram662_run32 := by decide +kernel

private theorem box12112_29_gram662_run : box12112_29_gram661_left.bind (run row12112Orientation.signs 34 0x6310619860988096908691838163806386929382936290529271907192869183718381638690936292719071903191837063936292719286768372839183508286328132) = box12112_29_gram662_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6310619860988096908691838163806386929382936290529271907192869183718381638690936292719071903191837063936292719286768372839183508286328132 box12112_29_gram662_run0_eq (box12112_29_gram662_run32_eq)

def box12112_29_gram662 : Tree 12 := .close 34 0x6310619860988096908691838163806386929382936290529271907192869183718381638690936292719071903191837063936292719286768372839183508286328132
private theorem box12112_29_gram662_checked : box12112_29_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram661_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram662_run (by decide +kernel)

private def box12112_29_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram661_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132))).map Grid.toRows)
private def box12112_29_gram663_run0 : Option (Grid 12) := box12112_29_gram663_run0Rows.map Grid.ofRows
private theorem box12112_29_gram663_run0_eq : (box12112_29_gram661_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132)) = box12112_29_gram663_run0 := by decide +kernel

private theorem box12112_29_gram663_run : box12112_29_gram661_right.bind (run row12112Orientation.signs 13 0x6194648384539182863243214310867376324021428572838132) = box12112_29_gram663_run0 :=
  box12112_29_gram663_run0_eq

def box12112_29_gram663 : Tree 12 := .close 13 0x6194648384539182863243214310867376324021428572838132
private theorem box12112_29_gram663_checked : box12112_29_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram661_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram663_run (by decide +kernel)

def box12112_29_gram661 : Tree 12 := .split 7 0x9183936292718673613260326130 2 8 (-85577842500924) box12112_29_gram662 box12112_29_gram663
private theorem box12112_29_gram661_checked : box12112_29_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram661_run box12112_29_gram661_left_eq box12112_29_gram661_right_eq box12112_29_gram662_checked box12112_29_gram663_checked

def box12112_29_gram657 : Tree 12 := .split 1 0x8132 3 6 (-13820310929882) box12112_29_gram658 box12112_29_gram661
private theorem box12112_29_gram657_checked : box12112_29_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram655_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram657_run box12112_29_gram657_left_eq box12112_29_gram657_right_eq box12112_29_gram658_checked box12112_29_gram661_checked

def box12112_29_gram655 : Tree 12 := .split 4 0x8673726350636532 2 8 (-96827986068340) box12112_29_gram656 box12112_29_gram657
private theorem box12112_29_gram655_checked : box12112_29_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram654_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram655_run box12112_29_gram655_left_eq box12112_29_gram655_right_eq box12112_29_gram656_checked box12112_29_gram657_checked

private def box12112_29_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram654_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_29_gram664_run0 : Option (Grid 12) := box12112_29_gram664_run0Rows.map Grid.ofRows
private theorem box12112_29_gram664_run0_eq : (box12112_29_gram654_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_29_gram664_run0 := by decide +kernel

private theorem box12112_29_gram664_run : box12112_29_gram654_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_29_gram664_run0 :=
  box12112_29_gram664_run0_eq

private def box12112_29_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram664_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
private def box12112_29_gram664_left : Option (Grid 12) := box12112_29_gram664_leftRows.map Grid.ofRows
private theorem box12112_29_gram664_left_eq : splitChild? row12112Orientation.signs box12112_29_gram664_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram664_left := by decide +kernel

private def box12112_29_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram664_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
private def box12112_29_gram664_right : Option (Grid 12) := box12112_29_gram664_rightRows.map Grid.ofRows
private theorem box12112_29_gram664_right_eq : splitChild? row12112Orientation.signs box12112_29_gram664_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram664_right := by decide +kernel

private def box12112_29_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram664_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132))).map Grid.toRows)
private def box12112_29_gram665_run0 : Option (Grid 12) := box12112_29_gram665_run0Rows.map Grid.ofRows
private theorem box12112_29_gram665_run0_eq : (box12112_29_gram664_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132)) = box12112_29_gram665_run0 := by decide +kernel

private theorem box12112_29_gram665_run : box12112_29_gram664_left.bind (run row12112Orientation.signs 8 0x92719183936276329271728386328132) = box12112_29_gram665_run0 :=
  box12112_29_gram665_run0_eq

private def box12112_29_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram665_run0 0 0 3 6 (9647608384046) false).map Grid.toRows)
private def box12112_29_gram665_left : Option (Grid 12) := box12112_29_gram665_leftRows.map Grid.ofRows
private theorem box12112_29_gram665_left_eq : splitChild? row12112Orientation.signs box12112_29_gram665_run0 0 0 3 6 (9647608384046) false = box12112_29_gram665_left := by decide +kernel

private def box12112_29_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram665_run0 0 0 3 6 (9647608384046) true).map Grid.toRows)
private def box12112_29_gram665_right : Option (Grid 12) := box12112_29_gram665_rightRows.map Grid.ofRows
private theorem box12112_29_gram665_right_eq : splitChild? row12112Orientation.signs box12112_29_gram665_run0 0 0 3 6 (9647608384046) true = box12112_29_gram665_right := by decide +kernel

private def box12112_29_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram665_left.bind (run row12112Orientation.signs 5 0x80328296928686738632))).map Grid.toRows)
private def box12112_29_gram666_run0 : Option (Grid 12) := box12112_29_gram666_run0Rows.map Grid.ofRows
private theorem box12112_29_gram666_run0_eq : (box12112_29_gram665_left.bind (run row12112Orientation.signs 5 0x80328296928686738632)) = box12112_29_gram666_run0 := by decide +kernel

private theorem box12112_29_gram666_run : box12112_29_gram665_left.bind (run row12112Orientation.signs 5 0x80328296928686738632) = box12112_29_gram666_run0 :=
  box12112_29_gram666_run0_eq

def box12112_29_gram666 : Tree 12 := .close 5 0x80328296928686738632
private theorem box12112_29_gram666_checked : box12112_29_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram665_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram666_run (by decide +kernel)

private def box12112_29_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram665_right.bind (run row12112Orientation.signs 23 0x80969086906550638692958265828632829692869271869091839063936290719031928686737263706365326032))).map Grid.toRows)
private def box12112_29_gram667_run0 : Option (Grid 12) := box12112_29_gram667_run0Rows.map Grid.ofRows
private theorem box12112_29_gram667_run0_eq : (box12112_29_gram665_right.bind (run row12112Orientation.signs 23 0x80969086906550638692958265828632829692869271869091839063936290719031928686737263706365326032)) = box12112_29_gram667_run0 := by decide +kernel

private theorem box12112_29_gram667_run : box12112_29_gram665_right.bind (run row12112Orientation.signs 23 0x80969086906550638692958265828632829692869271869091839063936290719031928686737263706365326032) = box12112_29_gram667_run0 :=
  box12112_29_gram667_run0_eq

def box12112_29_gram667 : Tree 12 := .close 23 0x80969086906550638692958265828632829692869271869091839063936290719031928686737263706365326032
private theorem box12112_29_gram667_checked : box12112_29_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram665_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram667_run (by decide +kernel)

def box12112_29_gram665 : Tree 12 := .split 8 0x92719183936276329271728386328132 3 6 (9647608384046) box12112_29_gram666 box12112_29_gram667
private theorem box12112_29_gram665_checked : box12112_29_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram665_run box12112_29_gram665_left_eq box12112_29_gram665_right_eq box12112_29_gram666_checked box12112_29_gram667_checked

private def box12112_29_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram664_right.bind (run row12112Orientation.signs 2 0x92714285))).map Grid.toRows)
private def box12112_29_gram668_run0 : Option (Grid 12) := box12112_29_gram668_run0Rows.map Grid.ofRows
private theorem box12112_29_gram668_run0_eq : (box12112_29_gram664_right.bind (run row12112Orientation.signs 2 0x92714285)) = box12112_29_gram668_run0 := by decide +kernel

private theorem box12112_29_gram668_run : box12112_29_gram664_right.bind (run row12112Orientation.signs 2 0x92714285) = box12112_29_gram668_run0 :=
  box12112_29_gram668_run0_eq

private def box12112_29_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram668_run0 0 0 3 6 (9647608384046) false).map Grid.toRows)
private def box12112_29_gram668_left : Option (Grid 12) := box12112_29_gram668_leftRows.map Grid.ofRows
private theorem box12112_29_gram668_left_eq : splitChild? row12112Orientation.signs box12112_29_gram668_run0 0 0 3 6 (9647608384046) false = box12112_29_gram668_left := by decide +kernel

private def box12112_29_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram668_run0 0 0 3 6 (9647608384046) true).map Grid.toRows)
private def box12112_29_gram668_right : Option (Grid 12) := box12112_29_gram668_rightRows.map Grid.ofRows
private theorem box12112_29_gram668_right_eq : splitChild? row12112Orientation.signs box12112_29_gram668_run0 0 0 3 6 (9647608384046) true = box12112_29_gram668_right := by decide +kernel

private def box12112_29_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram668_left.bind (run row12112Orientation.signs 5 0x90218673726361326032))).map Grid.toRows)
private def box12112_29_gram669_run0 : Option (Grid 12) := box12112_29_gram669_run0Rows.map Grid.ofRows
private theorem box12112_29_gram669_run0_eq : (box12112_29_gram668_left.bind (run row12112Orientation.signs 5 0x90218673726361326032)) = box12112_29_gram669_run0 := by decide +kernel

private theorem box12112_29_gram669_run : box12112_29_gram668_left.bind (run row12112Orientation.signs 5 0x90218673726361326032) = box12112_29_gram669_run0 :=
  box12112_29_gram669_run0_eq

private def box12112_29_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram669_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram669_left : Option (Grid 12) := box12112_29_gram669_leftRows.map Grid.ofRows
private theorem box12112_29_gram669_left_eq : splitChild? row12112Orientation.signs box12112_29_gram669_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram669_left := by decide +kernel

private def box12112_29_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram669_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram669_right : Option (Grid 12) := box12112_29_gram669_rightRows.map Grid.ofRows
private theorem box12112_29_gram669_right_eq : splitChild? row12112Orientation.signs box12112_29_gram669_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram669_right := by decide +kernel

private def box12112_29_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram669_left.bind (run row12112Orientation.signs 19 0x9063936292869071869091839063936292719071918370639362927192867683728386328132))).map Grid.toRows)
private def box12112_29_gram670_run0 : Option (Grid 12) := box12112_29_gram670_run0Rows.map Grid.ofRows
private theorem box12112_29_gram670_run0_eq : (box12112_29_gram669_left.bind (run row12112Orientation.signs 19 0x9063936292869071869091839063936292719071918370639362927192867683728386328132)) = box12112_29_gram670_run0 := by decide +kernel

private theorem box12112_29_gram670_run : box12112_29_gram669_left.bind (run row12112Orientation.signs 19 0x9063936292869071869091839063936292719071918370639362927192867683728386328132) = box12112_29_gram670_run0 :=
  box12112_29_gram670_run0_eq

private def box12112_29_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram670_run0 0 0 2 3 (98807678455542) false).map Grid.toRows)
private def box12112_29_gram670_left : Option (Grid 12) := box12112_29_gram670_leftRows.map Grid.ofRows
private theorem box12112_29_gram670_left_eq : splitChild? row12112Orientation.signs box12112_29_gram670_run0 0 0 2 3 (98807678455542) false = box12112_29_gram670_left := by decide +kernel

private def box12112_29_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram670_run0 0 0 2 3 (98807678455542) true).map Grid.toRows)
private def box12112_29_gram670_right : Option (Grid 12) := box12112_29_gram670_rightRows.map Grid.ofRows
private theorem box12112_29_gram670_right_eq : splitChild? row12112Orientation.signs box12112_29_gram670_run0 0 0 2 3 (98807678455542) true = box12112_29_gram670_right := by decide +kernel

private def box12112_29_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram670_left.bind (run row12112Orientation.signs 10 0x6194648384534321431042108632613240212130))).map Grid.toRows)
private def box12112_29_gram671_run0 : Option (Grid 12) := box12112_29_gram671_run0Rows.map Grid.ofRows
private theorem box12112_29_gram671_run0_eq : (box12112_29_gram670_left.bind (run row12112Orientation.signs 10 0x6194648384534321431042108632613240212130)) = box12112_29_gram671_run0 := by decide +kernel

private theorem box12112_29_gram671_run : box12112_29_gram670_left.bind (run row12112Orientation.signs 10 0x6194648384534321431042108632613240212130) = box12112_29_gram671_run0 :=
  box12112_29_gram671_run0_eq

def box12112_29_gram671 : Tree 12 := .close 10 0x6194648384534321431042108632613240212130
private theorem box12112_29_gram671_checked : box12112_29_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram670_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram671_run (by decide +kernel)

private def box12112_29_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram670_right.bind (run row12112Orientation.signs 18 0x918381929382917293628132927121303210829692867283918386328132927186902130))).map Grid.toRows)
private def box12112_29_gram672_run0 : Option (Grid 12) := box12112_29_gram672_run0Rows.map Grid.ofRows
private theorem box12112_29_gram672_run0_eq : (box12112_29_gram670_right.bind (run row12112Orientation.signs 18 0x918381929382917293628132927121303210829692867283918386328132927186902130)) = box12112_29_gram672_run0 := by decide +kernel

private theorem box12112_29_gram672_run : box12112_29_gram670_right.bind (run row12112Orientation.signs 18 0x918381929382917293628132927121303210829692867283918386328132927186902130) = box12112_29_gram672_run0 :=
  box12112_29_gram672_run0_eq

def box12112_29_gram672 : Tree 12 := .close 18 0x918381929382917293628132927121303210829692867283918386328132927186902130
private theorem box12112_29_gram672_checked : box12112_29_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram670_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram672_run (by decide +kernel)

def box12112_29_gram670 : Tree 12 := .split 19 0x9063936292869071869091839063936292719071918370639362927192867683728386328132 2 3 (98807678455542) box12112_29_gram671 box12112_29_gram672
private theorem box12112_29_gram670_checked : box12112_29_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram669_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram670_run box12112_29_gram670_left_eq box12112_29_gram670_right_eq box12112_29_gram671_checked box12112_29_gram672_checked

private def box12112_29_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram669_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310928686737632927140214285728371838132))).map Grid.toRows)
private def box12112_29_gram673_run0 : Option (Grid 12) := box12112_29_gram673_run0Rows.map Grid.ofRows
private theorem box12112_29_gram673_run0_eq : (box12112_29_gram669_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310928686737632927140214285728371838132)) = box12112_29_gram673_run0 := by decide +kernel

private theorem box12112_29_gram673_run : box12112_29_gram669_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310928686737632927140214285728371838132) = box12112_29_gram673_run0 :=
  box12112_29_gram673_run0_eq

def box12112_29_gram673 : Tree 12 := .close 16 0x6194648384539182863243214310928686737632927140214285728371838132
private theorem box12112_29_gram673_checked : box12112_29_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram669_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram673_run (by decide +kernel)

def box12112_29_gram669 : Tree 12 := .split 5 0x90218673726361326032 2 8 (-85577842500924) box12112_29_gram670 box12112_29_gram673
private theorem box12112_29_gram669_checked : box12112_29_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram668_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram669_run box12112_29_gram669_left_eq box12112_29_gram669_right_eq box12112_29_gram670_checked box12112_29_gram673_checked

private def box12112_29_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram668_right.bind (run row12112Orientation.signs 3 0x902161326032))).map Grid.toRows)
private def box12112_29_gram674_run0 : Option (Grid 12) := box12112_29_gram674_run0Rows.map Grid.ofRows
private theorem box12112_29_gram674_run0_eq : (box12112_29_gram668_right.bind (run row12112Orientation.signs 3 0x902161326032)) = box12112_29_gram674_run0 := by decide +kernel

private theorem box12112_29_gram674_run : box12112_29_gram668_right.bind (run row12112Orientation.signs 3 0x902161326032) = box12112_29_gram674_run0 :=
  box12112_29_gram674_run0_eq

private def box12112_29_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram674_run0 0 0 2 8 (-85577842500924) false).map Grid.toRows)
private def box12112_29_gram674_left : Option (Grid 12) := box12112_29_gram674_leftRows.map Grid.ofRows
private theorem box12112_29_gram674_left_eq : splitChild? row12112Orientation.signs box12112_29_gram674_run0 0 0 2 8 (-85577842500924) false = box12112_29_gram674_left := by decide +kernel

private def box12112_29_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram674_run0 0 0 2 8 (-85577842500924) true).map Grid.toRows)
private def box12112_29_gram674_right : Option (Grid 12) := box12112_29_gram674_rightRows.map Grid.ofRows
private theorem box12112_29_gram674_right_eq : splitChild? row12112Orientation.signs box12112_29_gram674_run0 0 0 2 8 (-85577842500924) true = box12112_29_gram674_right := by decide +kernel

private def box12112_29_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram674_left.bind (run row12112Orientation.signs 7 0x9071918370639362768386328132))).map Grid.toRows)
private def box12112_29_gram675_run0 : Option (Grid 12) := box12112_29_gram675_run0Rows.map Grid.ofRows
private theorem box12112_29_gram675_run0_eq : (box12112_29_gram674_left.bind (run row12112Orientation.signs 7 0x9071918370639362768386328132)) = box12112_29_gram675_run0 := by decide +kernel

private theorem box12112_29_gram675_run : box12112_29_gram674_left.bind (run row12112Orientation.signs 7 0x9071918370639362768386328132) = box12112_29_gram675_run0 :=
  box12112_29_gram675_run0_eq

private def box12112_29_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram675_run0 0 0 2 3 (98807678455542) false).map Grid.toRows)
private def box12112_29_gram675_left : Option (Grid 12) := box12112_29_gram675_leftRows.map Grid.ofRows
private theorem box12112_29_gram675_left_eq : splitChild? row12112Orientation.signs box12112_29_gram675_run0 0 0 2 3 (98807678455542) false = box12112_29_gram675_left := by decide +kernel

private def box12112_29_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram675_run0 0 0 2 3 (98807678455542) true).map Grid.toRows)
private def box12112_29_gram675_right : Option (Grid 12) := box12112_29_gram675_rightRows.map Grid.ofRows
private theorem box12112_29_gram675_right_eq : splitChild? row12112Orientation.signs box12112_29_gram675_run0 0 0 2 3 (98807678455542) true = box12112_29_gram675_right := by decide +kernel

private def box12112_29_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram675_left.bind (run row12112Orientation.signs 17 0x63216194648391838453936286324321869043104210906286526532603240212130))).map Grid.toRows)
private def box12112_29_gram676_run0 : Option (Grid 12) := box12112_29_gram676_run0Rows.map Grid.ofRows
private theorem box12112_29_gram676_run0_eq : (box12112_29_gram675_left.bind (run row12112Orientation.signs 17 0x63216194648391838453936286324321869043104210906286526532603240212130)) = box12112_29_gram676_run0 := by decide +kernel

private theorem box12112_29_gram676_run : box12112_29_gram675_left.bind (run row12112Orientation.signs 17 0x63216194648391838453936286324321869043104210906286526532603240212130) = box12112_29_gram676_run0 :=
  box12112_29_gram676_run0_eq

def box12112_29_gram676 : Tree 12 := .close 17 0x63216194648391838453936286324321869043104210906286526532603240212130
private theorem box12112_29_gram676_checked : box12112_29_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram675_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram676_run (by decide +kernel)

private def box12112_29_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram675_right.bind (run row12112Orientation.signs 15 0x916491836132643040634031432121304310421032108132603240212130))).map Grid.toRows)
private def box12112_29_gram677_run0 : Option (Grid 12) := box12112_29_gram677_run0Rows.map Grid.ofRows
private theorem box12112_29_gram677_run0_eq : (box12112_29_gram675_right.bind (run row12112Orientation.signs 15 0x916491836132643040634031432121304310421032108132603240212130)) = box12112_29_gram677_run0 := by decide +kernel

private theorem box12112_29_gram677_run : box12112_29_gram675_right.bind (run row12112Orientation.signs 15 0x916491836132643040634031432121304310421032108132603240212130) = box12112_29_gram677_run0 :=
  box12112_29_gram677_run0_eq

def box12112_29_gram677 : Tree 12 := .close 15 0x916491836132643040634031432121304310421032108132603240212130
private theorem box12112_29_gram677_checked : box12112_29_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram675_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram677_run (by decide +kernel)

def box12112_29_gram675 : Tree 12 := .split 7 0x9071918370639362768386328132 2 3 (98807678455542) box12112_29_gram676 box12112_29_gram677
private theorem box12112_29_gram675_checked : box12112_29_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram674_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram675_run box12112_29_gram675_left_eq box12112_29_gram675_right_eq box12112_29_gram676_checked box12112_29_gram677_checked

private def box12112_29_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram674_right.bind (run row12112Orientation.signs 16 0x6194648384539182863292714321431092868673763272814021428571838132))).map Grid.toRows)
private def box12112_29_gram678_run0 : Option (Grid 12) := box12112_29_gram678_run0Rows.map Grid.ofRows
private theorem box12112_29_gram678_run0_eq : (box12112_29_gram674_right.bind (run row12112Orientation.signs 16 0x6194648384539182863292714321431092868673763272814021428571838132)) = box12112_29_gram678_run0 := by decide +kernel

private theorem box12112_29_gram678_run : box12112_29_gram674_right.bind (run row12112Orientation.signs 16 0x6194648384539182863292714321431092868673763272814021428571838132) = box12112_29_gram678_run0 :=
  box12112_29_gram678_run0_eq

def box12112_29_gram678 : Tree 12 := .close 16 0x6194648384539182863292714321431092868673763272814021428571838132
private theorem box12112_29_gram678_checked : box12112_29_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram674_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram678_run (by decide +kernel)

def box12112_29_gram674 : Tree 12 := .split 3 0x902161326032 2 8 (-85577842500924) box12112_29_gram675 box12112_29_gram678
private theorem box12112_29_gram674_checked : box12112_29_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram668_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram674_run box12112_29_gram674_left_eq box12112_29_gram674_right_eq box12112_29_gram675_checked box12112_29_gram678_checked

def box12112_29_gram668 : Tree 12 := .split 2 0x92714285 3 6 (9647608384046) box12112_29_gram669 box12112_29_gram674
private theorem box12112_29_gram668_checked : box12112_29_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram668_run box12112_29_gram668_left_eq box12112_29_gram668_right_eq box12112_29_gram669_checked box12112_29_gram674_checked

def box12112_29_gram664 : Tree 12 := .split 1 0x6130 2 8 (-96827986068340) box12112_29_gram665 box12112_29_gram668
private theorem box12112_29_gram664_checked : box12112_29_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram664_run box12112_29_gram664_left_eq box12112_29_gram664_right_eq box12112_29_gram665_checked box12112_29_gram668_checked

def box12112_29_gram654 : Tree 12 := .split 1 0x7283 3 6 (-2086351272918) box12112_29_gram655 box12112_29_gram664
private theorem box12112_29_gram654_checked : box12112_29_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram653_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram654_run box12112_29_gram654_left_eq box12112_29_gram654_right_eq box12112_29_gram655_checked box12112_29_gram664_checked

private def box12112_29_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram653_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_29_gram679_run0 : Option (Grid 12) := box12112_29_gram679_run0Rows.map Grid.ofRows
private theorem box12112_29_gram679_run0_eq : (box12112_29_gram653_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_29_gram679_run0 := by decide +kernel

private theorem box12112_29_gram679_run : box12112_29_gram653_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_29_gram679_run0 :=
  box12112_29_gram679_run0_eq

def box12112_29_gram679 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_29_gram679_checked : box12112_29_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram679_run (by decide +kernel)

def box12112_29_gram653 : Tree 12 := .split 1 0x6032 2 8 (-74327698933507) box12112_29_gram654 box12112_29_gram679
private theorem box12112_29_gram653_checked : box12112_29_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram643_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram653_run box12112_29_gram653_left_eq box12112_29_gram653_right_eq box12112_29_gram654_checked box12112_29_gram679_checked

def box12112_29_gram643 : Tree 12 := .split 9 0x421032102130321021303210213032102130 3 6 (-25554270586845) box12112_29_gram644 box12112_29_gram653
theorem box12112_29_gram643_checked : box12112_29_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram643_run box12112_29_gram643_left_eq box12112_29_gram643_right_eq box12112_29_gram644_checked box12112_29_gram653_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
