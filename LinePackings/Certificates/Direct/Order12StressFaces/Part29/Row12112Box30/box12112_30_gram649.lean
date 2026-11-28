module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram379_right.bind (run row12112Orientation.signs 11 0x42103210213032102130321021303210213032102130))).map Grid.toRows)
private def box12112_30_gram649_run0 : Option (Grid 12) := box12112_30_gram649_run0Rows.map Grid.ofRows
private theorem box12112_30_gram649_run0_eq : (box12112_30_gram379_right.bind (run row12112Orientation.signs 11 0x42103210213032102130321021303210213032102130)) = box12112_30_gram649_run0 := by decide +kernel

private theorem box12112_30_gram649_run : box12112_30_gram379_right.bind (run row12112Orientation.signs 11 0x42103210213032102130321021303210213032102130) = box12112_30_gram649_run0 :=
  box12112_30_gram649_run0_eq

private def box12112_30_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram649_run0 0 0 3 6 (-25066624823154) false).map Grid.toRows)
private def box12112_30_gram649_left : Option (Grid 12) := box12112_30_gram649_leftRows.map Grid.ofRows
private theorem box12112_30_gram649_left_eq : splitChild? row12112Orientation.signs box12112_30_gram649_run0 0 0 3 6 (-25066624823154) false = box12112_30_gram649_left := by decide +kernel

private def box12112_30_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram649_run0 0 0 3 6 (-25066624823154) true).map Grid.toRows)
private def box12112_30_gram649_right : Option (Grid 12) := box12112_30_gram649_rightRows.map Grid.ofRows
private theorem box12112_30_gram649_right_eq : splitChild? row12112Orientation.signs box12112_30_gram649_run0 0 0 3 6 (-25066624823154) true = box12112_30_gram649_right := by decide +kernel

private theorem box12112_30_gram650_run : box12112_30_gram649_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram649_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram649_left

private def box12112_30_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram649_left 0 0 2 8 (-74785813889195) false).map Grid.toRows)
private def box12112_30_gram650_left : Option (Grid 12) := box12112_30_gram650_leftRows.map Grid.ofRows
private theorem box12112_30_gram650_left_eq : splitChild? row12112Orientation.signs box12112_30_gram649_left 0 0 2 8 (-74785813889195) false = box12112_30_gram650_left := by decide +kernel

private def box12112_30_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram649_left 0 0 2 8 (-74785813889195) true).map Grid.toRows)
private def box12112_30_gram650_right : Option (Grid 12) := box12112_30_gram650_rightRows.map Grid.ofRows
private theorem box12112_30_gram650_right_eq : splitChild? row12112Orientation.signs box12112_30_gram649_left 0 0 2 8 (-74785813889195) true = box12112_30_gram650_right := by decide +kernel

private def box12112_30_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram650_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_30_gram651_run0 : Option (Grid 12) := box12112_30_gram651_run0Rows.map Grid.ofRows
private theorem box12112_30_gram651_run0_eq : (box12112_30_gram650_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_30_gram651_run0 := by decide +kernel

private theorem box12112_30_gram651_run : box12112_30_gram650_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_30_gram651_run0 :=
  box12112_30_gram651_run0_eq

private def box12112_30_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram651_run0 0 0 3 6 (-48504215087945) false).map Grid.toRows)
private def box12112_30_gram651_left : Option (Grid 12) := box12112_30_gram651_leftRows.map Grid.ofRows
private theorem box12112_30_gram651_left_eq : splitChild? row12112Orientation.signs box12112_30_gram651_run0 0 0 3 6 (-48504215087945) false = box12112_30_gram651_left := by decide +kernel

private def box12112_30_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram651_run0 0 0 3 6 (-48504215087945) true).map Grid.toRows)
private def box12112_30_gram651_right : Option (Grid 12) := box12112_30_gram651_rightRows.map Grid.ofRows
private theorem box12112_30_gram651_right_eq : splitChild? row12112Orientation.signs box12112_30_gram651_run0 0 0 3 6 (-48504215087945) true = box12112_30_gram651_right := by decide +kernel

private def box12112_30_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram651_left.bind (run row12112Orientation.signs 5 0x82969285956286326532))).map Grid.toRows)
private def box12112_30_gram652_run0 : Option (Grid 12) := box12112_30_gram652_run0Rows.map Grid.ofRows
private theorem box12112_30_gram652_run0_eq : (box12112_30_gram651_left.bind (run row12112Orientation.signs 5 0x82969285956286326532)) = box12112_30_gram652_run0 := by decide +kernel

private theorem box12112_30_gram652_run : box12112_30_gram651_left.bind (run row12112Orientation.signs 5 0x82969285956286326532) = box12112_30_gram652_run0 :=
  box12112_30_gram652_run0_eq

def box12112_30_gram652 : Tree 12 := .close 5 0x82969285956286326532
private theorem box12112_30_gram652_checked : box12112_30_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram651_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram652_run (by decide +kernel)

private def box12112_30_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram651_right.bind (run row12112Orientation.signs 9 0x956292719183936271329271867372636532))).map Grid.toRows)
private def box12112_30_gram653_run0 : Option (Grid 12) := box12112_30_gram653_run0Rows.map Grid.ofRows
private theorem box12112_30_gram653_run0_eq : (box12112_30_gram651_right.bind (run row12112Orientation.signs 9 0x956292719183936271329271867372636532)) = box12112_30_gram653_run0 := by decide +kernel

private theorem box12112_30_gram653_run : box12112_30_gram651_right.bind (run row12112Orientation.signs 9 0x956292719183936271329271867372636532) = box12112_30_gram653_run0 :=
  box12112_30_gram653_run0_eq

private def box12112_30_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram653_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram653_left : Option (Grid 12) := box12112_30_gram653_leftRows.map Grid.ofRows
private theorem box12112_30_gram653_left_eq : splitChild? row12112Orientation.signs box12112_30_gram653_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram653_left := by decide +kernel

private def box12112_30_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram653_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram653_right : Option (Grid 12) := box12112_30_gram653_rightRows.map Grid.ofRows
private theorem box12112_30_gram653_right_eq : splitChild? row12112Orientation.signs box12112_30_gram653_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram653_right := by decide +kernel

private def box12112_30_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram653_left.bind (run row12112Orientation.signs 3 0x928692858632))).map Grid.toRows)
private def box12112_30_gram654_run0 : Option (Grid 12) := box12112_30_gram654_run0Rows.map Grid.ofRows
private theorem box12112_30_gram654_run0_eq : (box12112_30_gram653_left.bind (run row12112Orientation.signs 3 0x928692858632)) = box12112_30_gram654_run0 := by decide +kernel

private theorem box12112_30_gram654_run : box12112_30_gram653_left.bind (run row12112Orientation.signs 3 0x928692858632) = box12112_30_gram654_run0 :=
  box12112_30_gram654_run0_eq

def box12112_30_gram654 : Tree 12 := .close 3 0x928692858632
private theorem box12112_30_gram654_checked : box12112_30_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram654_run (by decide +kernel)

private def box12112_30_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram653_right.bind (run row12112Orientation.signs 23 0x82969285958295628632927182969286728386328296863292718296918393629271918393629271928691838132))).map Grid.toRows)
private def box12112_30_gram655_run0 : Option (Grid 12) := box12112_30_gram655_run0Rows.map Grid.ofRows
private theorem box12112_30_gram655_run0_eq : (box12112_30_gram653_right.bind (run row12112Orientation.signs 23 0x82969285958295628632927182969286728386328296863292718296918393629271918393629271928691838132)) = box12112_30_gram655_run0 := by decide +kernel

private theorem box12112_30_gram655_run : box12112_30_gram653_right.bind (run row12112Orientation.signs 23 0x82969285958295628632927182969286728386328296863292718296918393629271918393629271928691838132) = box12112_30_gram655_run0 :=
  box12112_30_gram655_run0_eq

def box12112_30_gram655 : Tree 12 := .close 23 0x82969285958295628632927182969286728386328296863292718296918393629271918393629271928691838132
private theorem box12112_30_gram655_checked : box12112_30_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram655_run (by decide +kernel)

def box12112_30_gram653 : Tree 12 := .split 9 0x956292719183936271329271867372636532 2 8 (-97240534856991) box12112_30_gram654 box12112_30_gram655
private theorem box12112_30_gram653_checked : box12112_30_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram651_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram653_run box12112_30_gram653_left_eq box12112_30_gram653_right_eq box12112_30_gram654_checked box12112_30_gram655_checked

def box12112_30_gram651 : Tree 12 := .split 4 0x9271728386328132 3 6 (-48504215087945) box12112_30_gram652 box12112_30_gram653
private theorem box12112_30_gram651_checked : box12112_30_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram650_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram651_run box12112_30_gram651_left_eq box12112_30_gram651_right_eq box12112_30_gram652_checked box12112_30_gram653_checked

private def box12112_30_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram650_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_30_gram656_run0 : Option (Grid 12) := box12112_30_gram656_run0Rows.map Grid.ofRows
private theorem box12112_30_gram656_run0_eq : (box12112_30_gram650_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_30_gram656_run0 := by decide +kernel

private theorem box12112_30_gram656_run : box12112_30_gram650_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_30_gram656_run0 :=
  box12112_30_gram656_run0_eq

def box12112_30_gram656 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_30_gram656_checked : box12112_30_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram650_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram656_run (by decide +kernel)

def box12112_30_gram650 : Tree 12 := .split 0 0x0 2 8 (-74785813889195) box12112_30_gram651 box12112_30_gram656
private theorem box12112_30_gram650_checked : box12112_30_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram649_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram650_run box12112_30_gram650_left_eq box12112_30_gram650_right_eq box12112_30_gram651_checked box12112_30_gram656_checked

private def box12112_30_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram649_right.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_30_gram657_run0 : Option (Grid 12) := box12112_30_gram657_run0Rows.map Grid.ofRows
private theorem box12112_30_gram657_run0_eq : (box12112_30_gram649_right.bind (run row12112Orientation.signs 1 0x6032)) = box12112_30_gram657_run0 := by decide +kernel

private theorem box12112_30_gram657_run : box12112_30_gram649_right.bind (run row12112Orientation.signs 1 0x6032) = box12112_30_gram657_run0 :=
  box12112_30_gram657_run0_eq

private def box12112_30_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram657_run0 0 0 2 8 (-74785813889195) false).map Grid.toRows)
private def box12112_30_gram657_left : Option (Grid 12) := box12112_30_gram657_leftRows.map Grid.ofRows
private theorem box12112_30_gram657_left_eq : splitChild? row12112Orientation.signs box12112_30_gram657_run0 0 0 2 8 (-74785813889195) false = box12112_30_gram657_left := by decide +kernel

private def box12112_30_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram657_run0 0 0 2 8 (-74785813889195) true).map Grid.toRows)
private def box12112_30_gram657_right : Option (Grid 12) := box12112_30_gram657_rightRows.map Grid.ofRows
private theorem box12112_30_gram657_right_eq : splitChild? row12112Orientation.signs box12112_30_gram657_run0 0 0 2 8 (-74785813889195) true = box12112_30_gram657_right := by decide +kernel

private def box12112_30_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram657_left.bind (run row12112Orientation.signs 2 0x72838132))).map Grid.toRows)
private def box12112_30_gram658_run0 : Option (Grid 12) := box12112_30_gram658_run0Rows.map Grid.ofRows
private theorem box12112_30_gram658_run0_eq : (box12112_30_gram657_left.bind (run row12112Orientation.signs 2 0x72838132)) = box12112_30_gram658_run0 := by decide +kernel

private theorem box12112_30_gram658_run : box12112_30_gram657_left.bind (run row12112Orientation.signs 2 0x72838132) = box12112_30_gram658_run0 :=
  box12112_30_gram658_run0_eq

private def box12112_30_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram658_run0 0 0 3 6 (-1629034558363) false).map Grid.toRows)
private def box12112_30_gram658_left : Option (Grid 12) := box12112_30_gram658_leftRows.map Grid.ofRows
private theorem box12112_30_gram658_left_eq : splitChild? row12112Orientation.signs box12112_30_gram658_run0 0 0 3 6 (-1629034558363) false = box12112_30_gram658_left := by decide +kernel

private def box12112_30_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram658_run0 0 0 3 6 (-1629034558363) true).map Grid.toRows)
private def box12112_30_gram658_right : Option (Grid 12) := box12112_30_gram658_rightRows.map Grid.ofRows
private theorem box12112_30_gram658_right_eq : splitChild? row12112Orientation.signs box12112_30_gram658_run0 0 0 3 6 (-1629034558363) true = box12112_30_gram658_right := by decide +kernel

private def box12112_30_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram658_left.bind (run row12112Orientation.signs 6 0x927191839362927186737263))).map Grid.toRows)
private def box12112_30_gram659_run0 : Option (Grid 12) := box12112_30_gram659_run0Rows.map Grid.ofRows
private theorem box12112_30_gram659_run0_eq : (box12112_30_gram658_left.bind (run row12112Orientation.signs 6 0x927191839362927186737263)) = box12112_30_gram659_run0 := by decide +kernel

private theorem box12112_30_gram659_run : box12112_30_gram658_left.bind (run row12112Orientation.signs 6 0x927191839362927186737263) = box12112_30_gram659_run0 :=
  box12112_30_gram659_run0_eq

private def box12112_30_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram659_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram659_left : Option (Grid 12) := box12112_30_gram659_leftRows.map Grid.ofRows
private theorem box12112_30_gram659_left_eq : splitChild? row12112Orientation.signs box12112_30_gram659_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram659_left := by decide +kernel

private def box12112_30_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram659_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram659_right : Option (Grid 12) := box12112_30_gram659_rightRows.map Grid.ofRows
private theorem box12112_30_gram659_right_eq : splitChild? row12112Orientation.signs box12112_30_gram659_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram659_right := by decide +kernel

private def box12112_30_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram659_left.bind (run row12112Orientation.signs 9 0x869286329271829692867283918386328132))).map Grid.toRows)
private def box12112_30_gram660_run0 : Option (Grid 12) := box12112_30_gram660_run0Rows.map Grid.ofRows
private theorem box12112_30_gram660_run0_eq : (box12112_30_gram659_left.bind (run row12112Orientation.signs 9 0x869286329271829692867283918386328132)) = box12112_30_gram660_run0 := by decide +kernel

private theorem box12112_30_gram660_run : box12112_30_gram659_left.bind (run row12112Orientation.signs 9 0x869286329271829692867283918386328132) = box12112_30_gram660_run0 :=
  box12112_30_gram660_run0_eq

def box12112_30_gram660 : Tree 12 := .close 9 0x869286329271829692867283918386328132
private theorem box12112_30_gram660_checked : box12112_30_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram659_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram660_run (by decide +kernel)

private theorem box12112_30_gram661_run : box12112_30_gram659_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram659_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram659_right

private def box12112_30_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram659_right 0 0 3 6 (-13347829690759) false).map Grid.toRows)
private def box12112_30_gram661_left : Option (Grid 12) := box12112_30_gram661_leftRows.map Grid.ofRows
private theorem box12112_30_gram661_left_eq : splitChild? row12112Orientation.signs box12112_30_gram659_right 0 0 3 6 (-13347829690759) false = box12112_30_gram661_left := by decide +kernel

private def box12112_30_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram659_right 0 0 3 6 (-13347829690759) true).map Grid.toRows)
private def box12112_30_gram661_right : Option (Grid 12) := box12112_30_gram661_rightRows.map Grid.ofRows
private theorem box12112_30_gram661_right_eq : splitChild? row12112Orientation.signs box12112_30_gram659_right 0 0 3 6 (-13347829690759) true = box12112_30_gram661_right := by decide +kernel

private def box12112_30_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram661_left.bind (run row12112Orientation.signs 7 0x9362613092868673863265326032))).map Grid.toRows)
private def box12112_30_gram662_run0 : Option (Grid 12) := box12112_30_gram662_run0Rows.map Grid.ofRows
private theorem box12112_30_gram662_run0_eq : (box12112_30_gram661_left.bind (run row12112Orientation.signs 7 0x9362613092868673863265326032)) = box12112_30_gram662_run0 := by decide +kernel

private theorem box12112_30_gram662_run : box12112_30_gram661_left.bind (run row12112Orientation.signs 7 0x9362613092868673863265326032) = box12112_30_gram662_run0 :=
  box12112_30_gram662_run0_eq

private def box12112_30_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram662_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram662_left : Option (Grid 12) := box12112_30_gram662_leftRows.map Grid.ofRows
private theorem box12112_30_gram662_left_eq : splitChild? row12112Orientation.signs box12112_30_gram662_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram662_left := by decide +kernel

private def box12112_30_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram662_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram662_right : Option (Grid 12) := box12112_30_gram662_rightRows.map Grid.ofRows
private theorem box12112_30_gram662_right_eq : splitChild? row12112Orientation.signs box12112_30_gram662_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram662_right := by decide +kernel

private def box12112_30_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram662_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283918386328132))).map Grid.toRows)
private def box12112_30_gram663_run0 : Option (Grid 12) := box12112_30_gram663_run0Rows.map Grid.ofRows
private theorem box12112_30_gram663_run0_eq : (box12112_30_gram662_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283918386328132)) = box12112_30_gram663_run0 := by decide +kernel

private theorem box12112_30_gram663_run : box12112_30_gram662_left.bind (run row12112Orientation.signs 11 0x92869285869295829562927192867283918386328132) = box12112_30_gram663_run0 :=
  box12112_30_gram663_run0_eq

def box12112_30_gram663 : Tree 12 := .close 11 0x92869285869295829562927192867283918386328132
private theorem box12112_30_gram663_checked : box12112_30_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram662_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram663_run (by decide +kernel)

private def box12112_30_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram662_right.bind (run row12112Orientation.signs 15 0x619464838453918286324321431086737632813240218130428572838032))).map Grid.toRows)
private def box12112_30_gram664_run0 : Option (Grid 12) := box12112_30_gram664_run0Rows.map Grid.ofRows
private theorem box12112_30_gram664_run0_eq : (box12112_30_gram662_right.bind (run row12112Orientation.signs 15 0x619464838453918286324321431086737632813240218130428572838032)) = box12112_30_gram664_run0 := by decide +kernel

private theorem box12112_30_gram664_run : box12112_30_gram662_right.bind (run row12112Orientation.signs 15 0x619464838453918286324321431086737632813240218130428572838032) = box12112_30_gram664_run0 :=
  box12112_30_gram664_run0_eq

def box12112_30_gram664 : Tree 12 := .close 15 0x619464838453918286324321431086737632813240218130428572838032
private theorem box12112_30_gram664_checked : box12112_30_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram662_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram664_run (by decide +kernel)

def box12112_30_gram662 : Tree 12 := .split 7 0x9362613092868673863265326032 2 8 (-86013174373093) box12112_30_gram663 box12112_30_gram664
private theorem box12112_30_gram662_checked : box12112_30_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram661_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram662_run box12112_30_gram662_left_eq box12112_30_gram662_right_eq box12112_30_gram663_checked box12112_30_gram664_checked

private def box12112_30_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram661_right.bind (run row12112Orientation.signs 4 0x8673613260326130))).map Grid.toRows)
private def box12112_30_gram665_run0 : Option (Grid 12) := box12112_30_gram665_run0Rows.map Grid.ofRows
private theorem box12112_30_gram665_run0_eq : (box12112_30_gram661_right.bind (run row12112Orientation.signs 4 0x8673613260326130)) = box12112_30_gram665_run0 := by decide +kernel

private theorem box12112_30_gram665_run : box12112_30_gram661_right.bind (run row12112Orientation.signs 4 0x8673613260326130) = box12112_30_gram665_run0 :=
  box12112_30_gram665_run0_eq

private def box12112_30_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram665_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram665_left : Option (Grid 12) := box12112_30_gram665_leftRows.map Grid.ofRows
private theorem box12112_30_gram665_left_eq : splitChild? row12112Orientation.signs box12112_30_gram665_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram665_left := by decide +kernel

private def box12112_30_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram665_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram665_right : Option (Grid 12) := box12112_30_gram665_rightRows.map Grid.ofRows
private theorem box12112_30_gram665_right_eq : splitChild? row12112Orientation.signs box12112_30_gram665_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram665_right := by decide +kernel

private def box12112_30_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram665_left.bind (run row12112Orientation.signs 26 0x21988196928691838163869293829362927192869183718381638690907190319183706393629271928676837283918386328132))).map Grid.toRows)
private def box12112_30_gram666_run0 : Option (Grid 12) := box12112_30_gram666_run0Rows.map Grid.ofRows
private theorem box12112_30_gram666_run0_eq : (box12112_30_gram665_left.bind (run row12112Orientation.signs 26 0x21988196928691838163869293829362927192869183718381638690907190319183706393629271928676837283918386328132)) = box12112_30_gram666_run0 := by decide +kernel

private theorem box12112_30_gram666_run : box12112_30_gram665_left.bind (run row12112Orientation.signs 26 0x21988196928691838163869293829362927192869183718381638690907190319183706393629271928676837283918386328132) = box12112_30_gram666_run0 :=
  box12112_30_gram666_run0_eq

def box12112_30_gram666 : Tree 12 := .close 26 0x21988196928691838163869293829362927192869183718381638690907190319183706393629271928676837283918386328132
private theorem box12112_30_gram666_checked : box12112_30_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram665_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram666_run (by decide +kernel)

private def box12112_30_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram665_right.bind (run row12112Orientation.signs 15 0x619464838453918286324321431086737632813240218130428572838032))).map Grid.toRows)
private def box12112_30_gram667_run0 : Option (Grid 12) := box12112_30_gram667_run0Rows.map Grid.ofRows
private theorem box12112_30_gram667_run0_eq : (box12112_30_gram665_right.bind (run row12112Orientation.signs 15 0x619464838453918286324321431086737632813240218130428572838032)) = box12112_30_gram667_run0 := by decide +kernel

private theorem box12112_30_gram667_run : box12112_30_gram665_right.bind (run row12112Orientation.signs 15 0x619464838453918286324321431086737632813240218130428572838032) = box12112_30_gram667_run0 :=
  box12112_30_gram667_run0_eq

def box12112_30_gram667 : Tree 12 := .close 15 0x619464838453918286324321431086737632813240218130428572838032
private theorem box12112_30_gram667_checked : box12112_30_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram665_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram667_run (by decide +kernel)

def box12112_30_gram665 : Tree 12 := .split 4 0x8673613260326130 2 8 (-86013174373093) box12112_30_gram666 box12112_30_gram667
private theorem box12112_30_gram665_checked : box12112_30_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram661_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram665_run box12112_30_gram665_left_eq box12112_30_gram665_right_eq box12112_30_gram666_checked box12112_30_gram667_checked

def box12112_30_gram661 : Tree 12 := .split 0 0x0 3 6 (-13347829690759) box12112_30_gram662 box12112_30_gram665
private theorem box12112_30_gram661_checked : box12112_30_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram659_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram661_run box12112_30_gram661_left_eq box12112_30_gram661_right_eq box12112_30_gram662_checked box12112_30_gram665_checked

def box12112_30_gram659 : Tree 12 := .split 6 0x927191839362927186737263 2 8 (-97240534856991) box12112_30_gram660 box12112_30_gram661
private theorem box12112_30_gram659_checked : box12112_30_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram659_run box12112_30_gram659_left_eq box12112_30_gram659_right_eq box12112_30_gram660_checked box12112_30_gram661_checked

private def box12112_30_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram658_right.bind (run row12112Orientation.signs 4 0x7263506365326130))).map Grid.toRows)
private def box12112_30_gram668_run0 : Option (Grid 12) := box12112_30_gram668_run0Rows.map Grid.ofRows
private theorem box12112_30_gram668_run0_eq : (box12112_30_gram658_right.bind (run row12112Orientation.signs 4 0x7263506365326130)) = box12112_30_gram668_run0 := by decide +kernel

private theorem box12112_30_gram668_run : box12112_30_gram658_right.bind (run row12112Orientation.signs 4 0x7263506365326130) = box12112_30_gram668_run0 :=
  box12112_30_gram668_run0_eq

private def box12112_30_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram668_run0 0 0 2 8 (-97240534856991) false).map Grid.toRows)
private def box12112_30_gram668_left : Option (Grid 12) := box12112_30_gram668_leftRows.map Grid.ofRows
private theorem box12112_30_gram668_left_eq : splitChild? row12112Orientation.signs box12112_30_gram668_run0 0 0 2 8 (-97240534856991) false = box12112_30_gram668_left := by decide +kernel

private def box12112_30_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram668_run0 0 0 2 8 (-97240534856991) true).map Grid.toRows)
private def box12112_30_gram668_right : Option (Grid 12) := box12112_30_gram668_rightRows.map Grid.ofRows
private theorem box12112_30_gram668_right_eq : splitChild? row12112Orientation.signs box12112_30_gram668_run0 0 0 2 8 (-97240534856991) true = box12112_30_gram668_right := by decide +kernel

private def box12112_30_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram668_left.bind (run row12112Orientation.signs 7 0x9271918393629271728386328132))).map Grid.toRows)
private def box12112_30_gram669_run0 : Option (Grid 12) := box12112_30_gram669_run0Rows.map Grid.ofRows
private theorem box12112_30_gram669_run0_eq : (box12112_30_gram668_left.bind (run row12112Orientation.signs 7 0x9271918393629271728386328132)) = box12112_30_gram669_run0 := by decide +kernel

private theorem box12112_30_gram669_run : box12112_30_gram668_left.bind (run row12112Orientation.signs 7 0x9271918393629271728386328132) = box12112_30_gram669_run0 :=
  box12112_30_gram669_run0_eq

private def box12112_30_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram669_run0 0 0 3 6 (10089760574032) false).map Grid.toRows)
private def box12112_30_gram669_left : Option (Grid 12) := box12112_30_gram669_leftRows.map Grid.ofRows
private theorem box12112_30_gram669_left_eq : splitChild? row12112Orientation.signs box12112_30_gram669_run0 0 0 3 6 (10089760574032) false = box12112_30_gram669_left := by decide +kernel

private def box12112_30_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram669_run0 0 0 3 6 (10089760574032) true).map Grid.toRows)
private def box12112_30_gram669_right : Option (Grid 12) := box12112_30_gram669_rightRows.map Grid.ofRows
private theorem box12112_30_gram669_right_eq : splitChild? row12112Orientation.signs box12112_30_gram669_run0 0 0 3 6 (10089760574032) true = box12112_30_gram669_right := by decide +kernel

private def box12112_30_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram669_left.bind (run row12112Orientation.signs 4 0x8296928686738632))).map Grid.toRows)
private def box12112_30_gram670_run0 : Option (Grid 12) := box12112_30_gram670_run0Rows.map Grid.ofRows
private theorem box12112_30_gram670_run0_eq : (box12112_30_gram669_left.bind (run row12112Orientation.signs 4 0x8296928686738632)) = box12112_30_gram670_run0 := by decide +kernel

private theorem box12112_30_gram670_run : box12112_30_gram669_left.bind (run row12112Orientation.signs 4 0x8296928686738632) = box12112_30_gram670_run0 :=
  box12112_30_gram670_run0_eq

def box12112_30_gram670 : Tree 12 := .close 4 0x8296928686738632
private theorem box12112_30_gram670_checked : box12112_30_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram669_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram670_run (by decide +kernel)

private def box12112_30_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram669_right.bind (run row12112Orientation.signs 6 0x803282968632829692868673))).map Grid.toRows)
private def box12112_30_gram671_run0 : Option (Grid 12) := box12112_30_gram671_run0Rows.map Grid.ofRows
private theorem box12112_30_gram671_run0_eq : (box12112_30_gram669_right.bind (run row12112Orientation.signs 6 0x803282968632829692868673)) = box12112_30_gram671_run0 := by decide +kernel

private theorem box12112_30_gram671_run : box12112_30_gram669_right.bind (run row12112Orientation.signs 6 0x803282968632829692868673) = box12112_30_gram671_run0 :=
  box12112_30_gram671_run0_eq

def box12112_30_gram671 : Tree 12 := .close 6 0x803282968632829692868673
private theorem box12112_30_gram671_checked : box12112_30_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram669_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram671_run (by decide +kernel)

def box12112_30_gram669 : Tree 12 := .split 7 0x9271918393629271728386328132 3 6 (10089760574032) box12112_30_gram670 box12112_30_gram671
private theorem box12112_30_gram669_checked : box12112_30_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram668_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram669_run box12112_30_gram669_left_eq box12112_30_gram669_right_eq box12112_30_gram670_checked box12112_30_gram671_checked

private def box12112_30_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram668_right.bind (run row12112Orientation.signs 3 0x927140214285))).map Grid.toRows)
private def box12112_30_gram672_run0 : Option (Grid 12) := box12112_30_gram672_run0Rows.map Grid.ofRows
private theorem box12112_30_gram672_run0_eq : (box12112_30_gram668_right.bind (run row12112Orientation.signs 3 0x927140214285)) = box12112_30_gram672_run0 := by decide +kernel

private theorem box12112_30_gram672_run : box12112_30_gram668_right.bind (run row12112Orientation.signs 3 0x927140214285) = box12112_30_gram672_run0 :=
  box12112_30_gram672_run0_eq

private def box12112_30_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram672_run0 0 0 3 6 (10089760574032) false).map Grid.toRows)
private def box12112_30_gram672_left : Option (Grid 12) := box12112_30_gram672_leftRows.map Grid.ofRows
private theorem box12112_30_gram672_left_eq : splitChild? row12112Orientation.signs box12112_30_gram672_run0 0 0 3 6 (10089760574032) false = box12112_30_gram672_left := by decide +kernel

private def box12112_30_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram672_run0 0 0 3 6 (10089760574032) true).map Grid.toRows)
private def box12112_30_gram672_right : Option (Grid 12) := box12112_30_gram672_rightRows.map Grid.ofRows
private theorem box12112_30_gram672_right_eq : splitChild? row12112Orientation.signs box12112_30_gram672_run0 0 0 3 6 (10089760574032) true = box12112_30_gram672_right := by decide +kernel

private def box12112_30_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram672_left.bind (run row12112Orientation.signs 6 0x902186737263863261326032))).map Grid.toRows)
private def box12112_30_gram673_run0 : Option (Grid 12) := box12112_30_gram673_run0Rows.map Grid.ofRows
private theorem box12112_30_gram673_run0_eq : (box12112_30_gram672_left.bind (run row12112Orientation.signs 6 0x902186737263863261326032)) = box12112_30_gram673_run0 := by decide +kernel

private theorem box12112_30_gram673_run : box12112_30_gram672_left.bind (run row12112Orientation.signs 6 0x902186737263863261326032) = box12112_30_gram673_run0 :=
  box12112_30_gram673_run0_eq

private def box12112_30_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram673_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram673_left : Option (Grid 12) := box12112_30_gram673_leftRows.map Grid.ofRows
private theorem box12112_30_gram673_left_eq : splitChild? row12112Orientation.signs box12112_30_gram673_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram673_left := by decide +kernel

private def box12112_30_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram673_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram673_right : Option (Grid 12) := box12112_30_gram673_rightRows.map Grid.ofRows
private theorem box12112_30_gram673_right_eq : splitChild? row12112Orientation.signs box12112_30_gram673_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram673_right := by decide +kernel

private def box12112_30_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram673_left.bind (run row12112Orientation.signs 23 0x91839362927192868690906393629286869091839063936292719071918370639362927192867683728386328132))).map Grid.toRows)
private def box12112_30_gram674_run0 : Option (Grid 12) := box12112_30_gram674_run0Rows.map Grid.ofRows
private theorem box12112_30_gram674_run0_eq : (box12112_30_gram673_left.bind (run row12112Orientation.signs 23 0x91839362927192868690906393629286869091839063936292719071918370639362927192867683728386328132)) = box12112_30_gram674_run0 := by decide +kernel

private theorem box12112_30_gram674_run : box12112_30_gram673_left.bind (run row12112Orientation.signs 23 0x91839362927192868690906393629286869091839063936292719071918370639362927192867683728386328132) = box12112_30_gram674_run0 :=
  box12112_30_gram674_run0_eq

private def box12112_30_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram674_run0 0 0 2 3 (99191982748568) false).map Grid.toRows)
private def box12112_30_gram674_left : Option (Grid 12) := box12112_30_gram674_leftRows.map Grid.ofRows
private theorem box12112_30_gram674_left_eq : splitChild? row12112Orientation.signs box12112_30_gram674_run0 0 0 2 3 (99191982748568) false = box12112_30_gram674_left := by decide +kernel

private def box12112_30_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram674_run0 0 0 2 3 (99191982748568) true).map Grid.toRows)
private def box12112_30_gram674_right : Option (Grid 12) := box12112_30_gram674_rightRows.map Grid.ofRows
private theorem box12112_30_gram674_right_eq : splitChild? row12112Orientation.signs box12112_30_gram674_run0 0 0 2 3 (99191982748568) true = box12112_30_gram674_right := by decide +kernel

private def box12112_30_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram674_left.bind (run row12112Orientation.signs 14 0x61946483845386929271432143104210928672838632613240212130))).map Grid.toRows)
private def box12112_30_gram675_run0 : Option (Grid 12) := box12112_30_gram675_run0Rows.map Grid.ofRows
private theorem box12112_30_gram675_run0_eq : (box12112_30_gram674_left.bind (run row12112Orientation.signs 14 0x61946483845386929271432143104210928672838632613240212130)) = box12112_30_gram675_run0 := by decide +kernel

private theorem box12112_30_gram675_run : box12112_30_gram674_left.bind (run row12112Orientation.signs 14 0x61946483845386929271432143104210928672838632613240212130) = box12112_30_gram675_run0 :=
  box12112_30_gram675_run0_eq

def box12112_30_gram675 : Tree 12 := .close 14 0x61946483845386929271432143104210928672838632613240212130
private theorem box12112_30_gram675_checked : box12112_30_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram674_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram675_run (by decide +kernel)

private def box12112_30_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram674_right.bind (run row12112Orientation.signs 19 0x9862863292718690213032108296928672839183906393829362863281326032927190712130))).map Grid.toRows)
private def box12112_30_gram676_run0 : Option (Grid 12) := box12112_30_gram676_run0Rows.map Grid.ofRows
private theorem box12112_30_gram676_run0_eq : (box12112_30_gram674_right.bind (run row12112Orientation.signs 19 0x9862863292718690213032108296928672839183906393829362863281326032927190712130)) = box12112_30_gram676_run0 := by decide +kernel

private theorem box12112_30_gram676_run : box12112_30_gram674_right.bind (run row12112Orientation.signs 19 0x9862863292718690213032108296928672839183906393829362863281326032927190712130) = box12112_30_gram676_run0 :=
  box12112_30_gram676_run0_eq

def box12112_30_gram676 : Tree 12 := .close 19 0x9862863292718690213032108296928672839183906393829362863281326032927190712130
private theorem box12112_30_gram676_checked : box12112_30_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram674_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram676_run (by decide +kernel)

def box12112_30_gram674 : Tree 12 := .split 23 0x91839362927192868690906393629286869091839063936292719071918370639362927192867683728386328132 2 3 (99191982748568) box12112_30_gram675 box12112_30_gram676
private theorem box12112_30_gram674_checked : box12112_30_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram673_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram674_run box12112_30_gram674_left_eq box12112_30_gram674_right_eq box12112_30_gram675_checked box12112_30_gram676_checked

private def box12112_30_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram673_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310928686737632813240218130428572838032))).map Grid.toRows)
private def box12112_30_gram677_run0 : Option (Grid 12) := box12112_30_gram677_run0Rows.map Grid.ofRows
private theorem box12112_30_gram677_run0_eq : (box12112_30_gram673_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310928686737632813240218130428572838032)) = box12112_30_gram677_run0 := by decide +kernel

private theorem box12112_30_gram677_run : box12112_30_gram673_right.bind (run row12112Orientation.signs 16 0x6194648384539182863243214310928686737632813240218130428572838032) = box12112_30_gram677_run0 :=
  box12112_30_gram677_run0_eq

def box12112_30_gram677 : Tree 12 := .close 16 0x6194648384539182863243214310928686737632813240218130428572838032
private theorem box12112_30_gram677_checked : box12112_30_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram677_run (by decide +kernel)

def box12112_30_gram673 : Tree 12 := .split 6 0x902186737263863261326032 2 8 (-86013174373093) box12112_30_gram674 box12112_30_gram677
private theorem box12112_30_gram673_checked : box12112_30_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram672_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram673_run box12112_30_gram673_left_eq box12112_30_gram673_right_eq box12112_30_gram674_checked box12112_30_gram677_checked

private def box12112_30_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram672_right.bind (run row12112Orientation.signs 9 0x403143107063936276838673906261326032))).map Grid.toRows)
private def box12112_30_gram678_run0 : Option (Grid 12) := box12112_30_gram678_run0Rows.map Grid.ofRows
private theorem box12112_30_gram678_run0_eq : (box12112_30_gram672_right.bind (run row12112Orientation.signs 9 0x403143107063936276838673906261326032)) = box12112_30_gram678_run0 := by decide +kernel

private theorem box12112_30_gram678_run : box12112_30_gram672_right.bind (run row12112Orientation.signs 9 0x403143107063936276838673906261326032) = box12112_30_gram678_run0 :=
  box12112_30_gram678_run0_eq

private def box12112_30_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram678_run0 0 0 2 8 (-86013174373093) false).map Grid.toRows)
private def box12112_30_gram678_left : Option (Grid 12) := box12112_30_gram678_leftRows.map Grid.ofRows
private theorem box12112_30_gram678_left_eq : splitChild? row12112Orientation.signs box12112_30_gram678_run0 0 0 2 8 (-86013174373093) false = box12112_30_gram678_left := by decide +kernel

private def box12112_30_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram678_run0 0 0 2 8 (-86013174373093) true).map Grid.toRows)
private def box12112_30_gram678_right : Option (Grid 12) := box12112_30_gram678_rightRows.map Grid.ofRows
private theorem box12112_30_gram678_right_eq : splitChild? row12112Orientation.signs box12112_30_gram678_run0 0 0 2 8 (-86013174373093) true = box12112_30_gram678_right := by decide +kernel

private def box12112_30_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram678_left.bind (run row12112Orientation.signs 9 0x907191837063936292717683728386328132))).map Grid.toRows)
private def box12112_30_gram679_run0 : Option (Grid 12) := box12112_30_gram679_run0Rows.map Grid.ofRows
private theorem box12112_30_gram679_run0_eq : (box12112_30_gram678_left.bind (run row12112Orientation.signs 9 0x907191837063936292717683728386328132)) = box12112_30_gram679_run0 := by decide +kernel

private theorem box12112_30_gram679_run : box12112_30_gram678_left.bind (run row12112Orientation.signs 9 0x907191837063936292717683728386328132) = box12112_30_gram679_run0 :=
  box12112_30_gram679_run0_eq

private def box12112_30_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram679_run0 0 0 2 3 (99191982748568) false).map Grid.toRows)
private def box12112_30_gram679_left : Option (Grid 12) := box12112_30_gram679_leftRows.map Grid.ofRows
private theorem box12112_30_gram679_left_eq : splitChild? row12112Orientation.signs box12112_30_gram679_run0 0 0 2 3 (99191982748568) false = box12112_30_gram679_left := by decide +kernel

private def box12112_30_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram679_run0 0 0 2 3 (99191982748568) true).map Grid.toRows)
private def box12112_30_gram679_right : Option (Grid 12) := box12112_30_gram679_rightRows.map Grid.ofRows
private theorem box12112_30_gram679_right_eq : splitChild? row12112Orientation.signs box12112_30_gram679_run0 0 0 2 3 (99191982748568) true = box12112_30_gram679_right := by decide +kernel

private def box12112_30_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram679_left.bind (run row12112Orientation.signs 14 0x32616194648384538632432186904310421090626032927140212130))).map Grid.toRows)
private def box12112_30_gram680_run0 : Option (Grid 12) := box12112_30_gram680_run0Rows.map Grid.ofRows
private theorem box12112_30_gram680_run0_eq : (box12112_30_gram679_left.bind (run row12112Orientation.signs 14 0x32616194648384538632432186904310421090626032927140212130)) = box12112_30_gram680_run0 := by decide +kernel

private theorem box12112_30_gram680_run : box12112_30_gram679_left.bind (run row12112Orientation.signs 14 0x32616194648384538632432186904310421090626032927140212130) = box12112_30_gram680_run0 :=
  box12112_30_gram680_run0_eq

def box12112_30_gram680 : Tree 12 := .close 14 0x32616194648384538632432186904310421090626032927140212130
private theorem box12112_30_gram680_checked : box12112_30_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram679_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram680_run (by decide +kernel)

private def box12112_30_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram679_right.bind (run row12112Orientation.signs 12 0x916464306132603240314321213043104210321040212130))).map Grid.toRows)
private def box12112_30_gram681_run0 : Option (Grid 12) := box12112_30_gram681_run0Rows.map Grid.ofRows
private theorem box12112_30_gram681_run0_eq : (box12112_30_gram679_right.bind (run row12112Orientation.signs 12 0x916464306132603240314321213043104210321040212130)) = box12112_30_gram681_run0 := by decide +kernel

private theorem box12112_30_gram681_run : box12112_30_gram679_right.bind (run row12112Orientation.signs 12 0x916464306132603240314321213043104210321040212130) = box12112_30_gram681_run0 :=
  box12112_30_gram681_run0_eq

def box12112_30_gram681 : Tree 12 := .close 12 0x916464306132603240314321213043104210321040212130
private theorem box12112_30_gram681_checked : box12112_30_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram679_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram681_run (by decide +kernel)

def box12112_30_gram679 : Tree 12 := .split 9 0x907191837063936292717683728386328132 2 3 (99191982748568) box12112_30_gram680 box12112_30_gram681
private theorem box12112_30_gram679_checked : box12112_30_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram678_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram679_run box12112_30_gram679_left_eq box12112_30_gram679_right_eq box12112_30_gram680_checked box12112_30_gram681_checked

private def box12112_30_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram678_right.bind (run row12112Orientation.signs 25 0x8641862184216430423061946483867384537632403153214321431072839182518281324021728081305120428591838032))).map Grid.toRows)
private def box12112_30_gram682_run0 : Option (Grid 12) := box12112_30_gram682_run0Rows.map Grid.ofRows
private theorem box12112_30_gram682_run0_eq : (box12112_30_gram678_right.bind (run row12112Orientation.signs 25 0x8641862184216430423061946483867384537632403153214321431072839182518281324021728081305120428591838032)) = box12112_30_gram682_run0 := by decide +kernel

private theorem box12112_30_gram682_run : box12112_30_gram678_right.bind (run row12112Orientation.signs 25 0x8641862184216430423061946483867384537632403153214321431072839182518281324021728081305120428591838032) = box12112_30_gram682_run0 :=
  box12112_30_gram682_run0_eq

def box12112_30_gram682 : Tree 12 := .close 25 0x8641862184216430423061946483867384537632403153214321431072839182518281324021728081305120428591838032
private theorem box12112_30_gram682_checked : box12112_30_gram682.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram678_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram682_run (by decide +kernel)

def box12112_30_gram678 : Tree 12 := .split 9 0x403143107063936276838673906261326032 2 8 (-86013174373093) box12112_30_gram679 box12112_30_gram682
private theorem box12112_30_gram678_checked : box12112_30_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram672_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram678_run box12112_30_gram678_left_eq box12112_30_gram678_right_eq box12112_30_gram679_checked box12112_30_gram682_checked

def box12112_30_gram672 : Tree 12 := .split 3 0x927140214285 3 6 (10089760574032) box12112_30_gram673 box12112_30_gram678
private theorem box12112_30_gram672_checked : box12112_30_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram668_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram672_run box12112_30_gram672_left_eq box12112_30_gram672_right_eq box12112_30_gram673_checked box12112_30_gram678_checked

def box12112_30_gram668 : Tree 12 := .split 4 0x7263506365326130 2 8 (-97240534856991) box12112_30_gram669 box12112_30_gram672
private theorem box12112_30_gram668_checked : box12112_30_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram668_run box12112_30_gram668_left_eq box12112_30_gram668_right_eq box12112_30_gram669_checked box12112_30_gram672_checked

def box12112_30_gram658 : Tree 12 := .split 2 0x72838132 3 6 (-1629034558363) box12112_30_gram659 box12112_30_gram668
private theorem box12112_30_gram658_checked : box12112_30_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram658_run box12112_30_gram658_left_eq box12112_30_gram658_right_eq box12112_30_gram659_checked box12112_30_gram668_checked

private def box12112_30_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram657_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_30_gram683_run0 : Option (Grid 12) := box12112_30_gram683_run0Rows.map Grid.ofRows
private theorem box12112_30_gram683_run0_eq : (box12112_30_gram657_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_30_gram683_run0 := by decide +kernel

private theorem box12112_30_gram683_run : box12112_30_gram657_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_30_gram683_run0 :=
  box12112_30_gram683_run0_eq

def box12112_30_gram683 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_30_gram683_checked : box12112_30_gram683.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram657_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram683_run (by decide +kernel)

def box12112_30_gram657 : Tree 12 := .split 1 0x6032 2 8 (-74785813889195) box12112_30_gram658 box12112_30_gram683
private theorem box12112_30_gram657_checked : box12112_30_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram649_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram657_run box12112_30_gram657_left_eq box12112_30_gram657_right_eq box12112_30_gram658_checked box12112_30_gram683_checked

def box12112_30_gram649 : Tree 12 := .split 11 0x42103210213032102130321021303210213032102130 3 6 (-25066624823154) box12112_30_gram650 box12112_30_gram657
theorem box12112_30_gram649_checked : box12112_30_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram379_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram649_run box12112_30_gram649_left_eq box12112_30_gram649_right_eq box12112_30_gram650_checked box12112_30_gram657_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
