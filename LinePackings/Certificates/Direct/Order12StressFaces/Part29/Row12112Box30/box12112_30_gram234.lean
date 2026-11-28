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
private def box12112_30_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram198_right.bind (run row12112Orientation.signs 7 0x7532752172837263863251322130))).map Grid.toRows)
private def box12112_30_gram234_run0 : Option (Grid 12) := box12112_30_gram234_run0Rows.map Grid.ofRows
private theorem box12112_30_gram234_run0_eq : (box12112_30_gram198_right.bind (run row12112Orientation.signs 7 0x7532752172837263863251322130)) = box12112_30_gram234_run0 := by decide +kernel

private theorem box12112_30_gram234_run : box12112_30_gram198_right.bind (run row12112Orientation.signs 7 0x7532752172837263863251322130) = box12112_30_gram234_run0 :=
  box12112_30_gram234_run0_eq

private def box12112_30_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram234_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram234_left : Option (Grid 12) := box12112_30_gram234_leftRows.map Grid.ofRows
private theorem box12112_30_gram234_left_eq : splitChild? row12112Orientation.signs box12112_30_gram234_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram234_left := by decide +kernel

private def box12112_30_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram234_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram234_right : Option (Grid 12) := box12112_30_gram234_rightRows.map Grid.ofRows
private theorem box12112_30_gram234_right_eq : splitChild? row12112Orientation.signs box12112_30_gram234_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram234_right := by decide +kernel

private def box12112_30_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram234_left.bind (run row12112Orientation.signs 4 0x9362927186736132))).map Grid.toRows)
private def box12112_30_gram235_run0 : Option (Grid 12) := box12112_30_gram235_run0Rows.map Grid.ofRows
private theorem box12112_30_gram235_run0_eq : (box12112_30_gram234_left.bind (run row12112Orientation.signs 4 0x9362927186736132)) = box12112_30_gram235_run0 := by decide +kernel

private theorem box12112_30_gram235_run : box12112_30_gram234_left.bind (run row12112Orientation.signs 4 0x9362927186736132) = box12112_30_gram235_run0 :=
  box12112_30_gram235_run0_eq

private def box12112_30_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram235_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram235_left : Option (Grid 12) := box12112_30_gram235_leftRows.map Grid.ofRows
private theorem box12112_30_gram235_left_eq : splitChild? row12112Orientation.signs box12112_30_gram235_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram235_left := by decide +kernel

private def box12112_30_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram235_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram235_right : Option (Grid 12) := box12112_30_gram235_rightRows.map Grid.ofRows
private theorem box12112_30_gram235_right_eq : splitChild? row12112Orientation.signs box12112_30_gram235_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram235_right := by decide +kernel

private def box12112_30_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram235_left.bind (run row12112Orientation.signs 5 0x71967683918386328132))).map Grid.toRows)
private def box12112_30_gram236_run0 : Option (Grid 12) := box12112_30_gram236_run0Rows.map Grid.ofRows
private theorem box12112_30_gram236_run0_eq : (box12112_30_gram235_left.bind (run row12112Orientation.signs 5 0x71967683918386328132)) = box12112_30_gram236_run0 := by decide +kernel

private theorem box12112_30_gram236_run : box12112_30_gram235_left.bind (run row12112Orientation.signs 5 0x71967683918386328132) = box12112_30_gram236_run0 :=
  box12112_30_gram236_run0_eq

def box12112_30_gram236 : Tree 12 := .close 5 0x71967683918386328132
private theorem box12112_30_gram236_checked : box12112_30_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram235_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram236_run (by decide +kernel)

private def box12112_30_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram235_right.bind (run row12112Orientation.signs 3 0x713292867285))).map Grid.toRows)
private def box12112_30_gram237_run0 : Option (Grid 12) := box12112_30_gram237_run0Rows.map Grid.ofRows
private theorem box12112_30_gram237_run0_eq : (box12112_30_gram235_right.bind (run row12112Orientation.signs 3 0x713292867285)) = box12112_30_gram237_run0 := by decide +kernel

private theorem box12112_30_gram237_run : box12112_30_gram235_right.bind (run row12112Orientation.signs 3 0x713292867285) = box12112_30_gram237_run0 :=
  box12112_30_gram237_run0_eq

private def box12112_30_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram237_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram237_left : Option (Grid 12) := box12112_30_gram237_leftRows.map Grid.ofRows
private theorem box12112_30_gram237_left_eq : splitChild? row12112Orientation.signs box12112_30_gram237_run0 0 0 2 3 (47809034999479) false = box12112_30_gram237_left := by decide +kernel

private def box12112_30_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram237_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram237_right : Option (Grid 12) := box12112_30_gram237_rightRows.map Grid.ofRows
private theorem box12112_30_gram237_right_eq : splitChild? row12112Orientation.signs box12112_30_gram237_run0 0 0 2 3 (47809034999479) true = box12112_30_gram237_right := by decide +kernel

private def box12112_30_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram237_left.bind (run row12112Orientation.signs 23 0x61946481869090628491907180318196928691839362906286528152863265328132713261327032603292712130))).map Grid.toRows)
private def box12112_30_gram238_run0 : Option (Grid 12) := box12112_30_gram238_run0Rows.map Grid.ofRows
private theorem box12112_30_gram238_run0_eq : (box12112_30_gram237_left.bind (run row12112Orientation.signs 23 0x61946481869090628491907180318196928691839362906286528152863265328132713261327032603292712130)) = box12112_30_gram238_run0 := by decide +kernel

private theorem box12112_30_gram238_run : box12112_30_gram237_left.bind (run row12112Orientation.signs 23 0x61946481869090628491907180318196928691839362906286528152863265328132713261327032603292712130) = box12112_30_gram238_run0 :=
  box12112_30_gram238_run0_eq

def box12112_30_gram238 : Tree 12 := .close 23 0x61946481869090628491907180318196928691839362906286528152863265328132713261327032603292712130
private theorem box12112_30_gram238_checked : box12112_30_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram237_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram238_run (by decide +kernel)

private def box12112_30_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram237_right.bind (run row12112Orientation.signs 7 0x8196918381638632813261322130))).map Grid.toRows)
private def box12112_30_gram239_run0 : Option (Grid 12) := box12112_30_gram239_run0Rows.map Grid.ofRows
private theorem box12112_30_gram239_run0_eq : (box12112_30_gram237_right.bind (run row12112Orientation.signs 7 0x8196918381638632813261322130)) = box12112_30_gram239_run0 := by decide +kernel

private theorem box12112_30_gram239_run : box12112_30_gram237_right.bind (run row12112Orientation.signs 7 0x8196918381638632813261322130) = box12112_30_gram239_run0 :=
  box12112_30_gram239_run0_eq

def box12112_30_gram239 : Tree 12 := .close 7 0x8196918381638632813261322130
private theorem box12112_30_gram239_checked : box12112_30_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram237_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram239_run (by decide +kernel)

def box12112_30_gram237 : Tree 12 := .split 3 0x713292867285 2 3 (47809034999479) box12112_30_gram238 box12112_30_gram239
private theorem box12112_30_gram237_checked : box12112_30_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram235_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram237_run box12112_30_gram237_left_eq box12112_30_gram237_right_eq box12112_30_gram238_checked box12112_30_gram239_checked

def box12112_30_gram235 : Tree 12 := .split 4 0x9362927186736132 2 8 (-153377337276482) box12112_30_gram236 box12112_30_gram237
private theorem box12112_30_gram235_checked : box12112_30_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram234_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram235_run box12112_30_gram235_left_eq box12112_30_gram235_right_eq box12112_30_gram236_checked box12112_30_gram237_checked

private def box12112_30_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram234_right.bind (run row12112Orientation.signs 4 0x9362927186736132))).map Grid.toRows)
private def box12112_30_gram240_run0 : Option (Grid 12) := box12112_30_gram240_run0Rows.map Grid.ofRows
private theorem box12112_30_gram240_run0_eq : (box12112_30_gram234_right.bind (run row12112Orientation.signs 4 0x9362927186736132)) = box12112_30_gram240_run0 := by decide +kernel

private theorem box12112_30_gram240_run : box12112_30_gram234_right.bind (run row12112Orientation.signs 4 0x9362927186736132) = box12112_30_gram240_run0 :=
  box12112_30_gram240_run0_eq

private def box12112_30_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram240_run0 0 0 2 8 (-153377337276482) false).map Grid.toRows)
private def box12112_30_gram240_left : Option (Grid 12) := box12112_30_gram240_leftRows.map Grid.ofRows
private theorem box12112_30_gram240_left_eq : splitChild? row12112Orientation.signs box12112_30_gram240_run0 0 0 2 8 (-153377337276482) false = box12112_30_gram240_left := by decide +kernel

private def box12112_30_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram240_run0 0 0 2 8 (-153377337276482) true).map Grid.toRows)
private def box12112_30_gram240_right : Option (Grid 12) := box12112_30_gram240_rightRows.map Grid.ofRows
private theorem box12112_30_gram240_right_eq : splitChild? row12112Orientation.signs box12112_30_gram240_run0 0 0 2 8 (-153377337276482) true = box12112_30_gram240_right := by decide +kernel

private def box12112_30_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram240_left.bind (run row12112Orientation.signs 4 0x8196918386328132))).map Grid.toRows)
private def box12112_30_gram241_run0 : Option (Grid 12) := box12112_30_gram241_run0Rows.map Grid.ofRows
private theorem box12112_30_gram241_run0_eq : (box12112_30_gram240_left.bind (run row12112Orientation.signs 4 0x8196918386328132)) = box12112_30_gram241_run0 := by decide +kernel

private theorem box12112_30_gram241_run : box12112_30_gram240_left.bind (run row12112Orientation.signs 4 0x8196918386328132) = box12112_30_gram241_run0 :=
  box12112_30_gram241_run0_eq

def box12112_30_gram241 : Tree 12 := .close 4 0x8196918386328132
private theorem box12112_30_gram241_checked : box12112_30_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram241_run (by decide +kernel)

private def box12112_30_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram240_right.bind (run row12112Orientation.signs 2 0x92867285))).map Grid.toRows)
private def box12112_30_gram242_run0 : Option (Grid 12) := box12112_30_gram242_run0Rows.map Grid.ofRows
private theorem box12112_30_gram242_run0_eq : (box12112_30_gram240_right.bind (run row12112Orientation.signs 2 0x92867285)) = box12112_30_gram242_run0 := by decide +kernel

private theorem box12112_30_gram242_run : box12112_30_gram240_right.bind (run row12112Orientation.signs 2 0x92867285) = box12112_30_gram242_run0 :=
  box12112_30_gram242_run0_eq

private def box12112_30_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram242_run0 0 0 2 3 (47809034999479) false).map Grid.toRows)
private def box12112_30_gram242_left : Option (Grid 12) := box12112_30_gram242_leftRows.map Grid.ofRows
private theorem box12112_30_gram242_left_eq : splitChild? row12112Orientation.signs box12112_30_gram242_run0 0 0 2 3 (47809034999479) false = box12112_30_gram242_left := by decide +kernel

private def box12112_30_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram242_run0 0 0 2 3 (47809034999479) true).map Grid.toRows)
private def box12112_30_gram242_right : Option (Grid 12) := box12112_30_gram242_rightRows.map Grid.ofRows
private theorem box12112_30_gram242_right_eq : splitChild? row12112Orientation.signs box12112_30_gram242_run0 0 0 2 3 (47809034999479) true = box12112_30_gram242_right := by decide +kernel

private def box12112_30_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram242_left.bind (run row12112Orientation.signs 25 0x6194649164818490918393629062408184919271819692867283918393628652815265328132713261325132603292712130))).map Grid.toRows)
private def box12112_30_gram243_run0 : Option (Grid 12) := box12112_30_gram243_run0Rows.map Grid.ofRows
private theorem box12112_30_gram243_run0_eq : (box12112_30_gram242_left.bind (run row12112Orientation.signs 25 0x6194649164818490918393629062408184919271819692867283918393628652815265328132713261325132603292712130)) = box12112_30_gram243_run0 := by decide +kernel

private theorem box12112_30_gram243_run : box12112_30_gram242_left.bind (run row12112Orientation.signs 25 0x6194649164818490918393629062408184919271819692867283918393628652815265328132713261325132603292712130) = box12112_30_gram243_run0 :=
  box12112_30_gram243_run0_eq

def box12112_30_gram243 : Tree 12 := .close 25 0x6194649164818490918393629062408184919271819692867283918393628652815265328132713261325132603292712130
private theorem box12112_30_gram243_checked : box12112_30_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram242_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram243_run (by decide +kernel)

private def box12112_30_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram242_right.bind (run row12112Orientation.signs 10 0x6198819691838673815286327632813261322130))).map Grid.toRows)
private def box12112_30_gram244_run0 : Option (Grid 12) := box12112_30_gram244_run0Rows.map Grid.ofRows
private theorem box12112_30_gram244_run0_eq : (box12112_30_gram242_right.bind (run row12112Orientation.signs 10 0x6198819691838673815286327632813261322130)) = box12112_30_gram244_run0 := by decide +kernel

private theorem box12112_30_gram244_run : box12112_30_gram242_right.bind (run row12112Orientation.signs 10 0x6198819691838673815286327632813261322130) = box12112_30_gram244_run0 :=
  box12112_30_gram244_run0_eq

def box12112_30_gram244 : Tree 12 := .close 10 0x6198819691838673815286327632813261322130
private theorem box12112_30_gram244_checked : box12112_30_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram242_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram244_run (by decide +kernel)

def box12112_30_gram242 : Tree 12 := .split 2 0x92867285 2 3 (47809034999479) box12112_30_gram243 box12112_30_gram244
private theorem box12112_30_gram242_checked : box12112_30_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram240_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram242_run box12112_30_gram242_left_eq box12112_30_gram242_right_eq box12112_30_gram243_checked box12112_30_gram244_checked

def box12112_30_gram240 : Tree 12 := .split 4 0x9362927186736132 2 8 (-153377337276482) box12112_30_gram241 box12112_30_gram242
private theorem box12112_30_gram240_checked : box12112_30_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram234_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram240_run box12112_30_gram240_left_eq box12112_30_gram240_right_eq box12112_30_gram241_checked box12112_30_gram242_checked

def box12112_30_gram234 : Tree 12 := .split 7 0x7532752172837263863251322130 3 6 (-13386241291612) box12112_30_gram235 box12112_30_gram240
theorem box12112_30_gram234_checked : box12112_30_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram198_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram234_run box12112_30_gram234_left_eq box12112_30_gram234_right_eq box12112_30_gram235_checked box12112_30_gram240_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
