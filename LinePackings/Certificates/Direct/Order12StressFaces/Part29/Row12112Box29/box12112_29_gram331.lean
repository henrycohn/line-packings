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
private def box12112_29_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram207_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_29_gram331_run0 : Option (Grid 12) := box12112_29_gram331_run0Rows.map Grid.ofRows
private theorem box12112_29_gram331_run0_eq : (box12112_29_gram207_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_29_gram331_run0 := by decide +kernel

private theorem box12112_29_gram331_run : box12112_29_gram207_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_29_gram331_run0 :=
  box12112_29_gram331_run0_eq

private def box12112_29_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram331_run0 0 0 3 6 (-2111913671677) false).map Grid.toRows)
private def box12112_29_gram331_left : Option (Grid 12) := box12112_29_gram331_leftRows.map Grid.ofRows
private theorem box12112_29_gram331_left_eq : splitChild? row12112Orientation.signs box12112_29_gram331_run0 0 0 3 6 (-2111913671677) false = box12112_29_gram331_left := by decide +kernel

private def box12112_29_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram331_run0 0 0 3 6 (-2111913671677) true).map Grid.toRows)
private def box12112_29_gram331_right : Option (Grid 12) := box12112_29_gram331_rightRows.map Grid.ofRows
private theorem box12112_29_gram331_right_eq : splitChild? row12112Orientation.signs box12112_29_gram331_run0 0 0 3 6 (-2111913671677) true = box12112_29_gram331_right := by decide +kernel

private def box12112_29_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132))).map Grid.toRows)
private def box12112_29_gram332_run0 : Option (Grid 12) := box12112_29_gram332_run0Rows.map Grid.ofRows
private theorem box12112_29_gram332_run0_eq : (box12112_29_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132)) = box12112_29_gram332_run0 := by decide +kernel

private theorem box12112_29_gram332_run : box12112_29_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132) = box12112_29_gram332_run0 :=
  box12112_29_gram332_run0_eq

private def box12112_29_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram332_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram332_left : Option (Grid 12) := box12112_29_gram332_leftRows.map Grid.ofRows
private theorem box12112_29_gram332_left_eq : splitChild? row12112Orientation.signs box12112_29_gram332_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram332_left := by decide +kernel

private def box12112_29_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram332_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram332_right : Option (Grid 12) := box12112_29_gram332_rightRows.map Grid.ofRows
private theorem box12112_29_gram332_right_eq : splitChild? row12112Orientation.signs box12112_29_gram332_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram332_right := by decide +kernel

private def box12112_29_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram332_left.bind (run row12112Orientation.signs 9 0x329882969362927192867283918386328132))).map Grid.toRows)
private def box12112_29_gram333_run0 : Option (Grid 12) := box12112_29_gram333_run0Rows.map Grid.ofRows
private theorem box12112_29_gram333_run0_eq : (box12112_29_gram332_left.bind (run row12112Orientation.signs 9 0x329882969362927192867283918386328132)) = box12112_29_gram333_run0 := by decide +kernel

private theorem box12112_29_gram333_run : box12112_29_gram332_left.bind (run row12112Orientation.signs 9 0x329882969362927192867283918386328132) = box12112_29_gram333_run0 :=
  box12112_29_gram333_run0_eq

def box12112_29_gram333 : Tree 12 := .close 9 0x329882969362927192867283918386328132
private theorem box12112_29_gram333_checked : box12112_29_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram333_run (by decide +kernel)

private theorem box12112_29_gram334_run : box12112_29_gram332_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram332_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram332_right

private def box12112_29_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram332_right 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram334_left : Option (Grid 12) := box12112_29_gram334_leftRows.map Grid.ofRows
private theorem box12112_29_gram334_left_eq : splitChild? row12112Orientation.signs box12112_29_gram332_right 0 0 2 3 (65621689407878) false = box12112_29_gram334_left := by decide +kernel

private def box12112_29_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram332_right 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram334_right : Option (Grid 12) := box12112_29_gram334_rightRows.map Grid.ofRows
private theorem box12112_29_gram334_right_eq : splitChild? row12112Orientation.signs box12112_29_gram332_right 0 0 2 3 (65621689407878) true = box12112_29_gram334_right := by decide +kernel

private def box12112_29_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram334_left.bind (run row12112Orientation.signs 9 0x503275217283506286326532513260322130))).map Grid.toRows)
private def box12112_29_gram335_run0 : Option (Grid 12) := box12112_29_gram335_run0Rows.map Grid.ofRows
private theorem box12112_29_gram335_run0_eq : (box12112_29_gram334_left.bind (run row12112Orientation.signs 9 0x503275217283506286326532513260322130)) = box12112_29_gram335_run0 := by decide +kernel

private theorem box12112_29_gram335_run : box12112_29_gram334_left.bind (run row12112Orientation.signs 9 0x503275217283506286326532513260322130) = box12112_29_gram335_run0 :=
  box12112_29_gram335_run0_eq

private def box12112_29_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram335_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram335_left : Option (Grid 12) := box12112_29_gram335_leftRows.map Grid.ofRows
private theorem box12112_29_gram335_left_eq : splitChild? row12112Orientation.signs box12112_29_gram335_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram335_left := by decide +kernel

private def box12112_29_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram335_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram335_right : Option (Grid 12) := box12112_29_gram335_rightRows.map Grid.ofRows
private theorem box12112_29_gram335_right_eq : splitChild? row12112Orientation.signs box12112_29_gram335_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram335_right := by decide +kernel

private def box12112_29_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram335_left.bind (run row12112Orientation.signs 4 0x8673726393626132))).map Grid.toRows)
private def box12112_29_gram336_run0 : Option (Grid 12) := box12112_29_gram336_run0Rows.map Grid.ofRows
private theorem box12112_29_gram336_run0_eq : (box12112_29_gram335_left.bind (run row12112Orientation.signs 4 0x8673726393626132)) = box12112_29_gram336_run0 := by decide +kernel

private theorem box12112_29_gram336_run : box12112_29_gram335_left.bind (run row12112Orientation.signs 4 0x8673726393626132) = box12112_29_gram336_run0 :=
  box12112_29_gram336_run0_eq

private def box12112_29_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram336_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram336_left : Option (Grid 12) := box12112_29_gram336_leftRows.map Grid.ofRows
private theorem box12112_29_gram336_left_eq : splitChild? row12112Orientation.signs box12112_29_gram336_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram336_left := by decide +kernel

private def box12112_29_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram336_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram336_right : Option (Grid 12) := box12112_29_gram336_rightRows.map Grid.ofRows
private theorem box12112_29_gram336_right_eq : splitChild? row12112Orientation.signs box12112_29_gram336_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram336_right := by decide +kernel

private def box12112_29_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram336_left.bind (run row12112Orientation.signs 13 0x6198819681638692917292719286728391837183815286328132))).map Grid.toRows)
private def box12112_29_gram337_run0 : Option (Grid 12) := box12112_29_gram337_run0Rows.map Grid.ofRows
private theorem box12112_29_gram337_run0_eq : (box12112_29_gram336_left.bind (run row12112Orientation.signs 13 0x6198819681638692917292719286728391837183815286328132)) = box12112_29_gram337_run0 := by decide +kernel

private theorem box12112_29_gram337_run : box12112_29_gram336_left.bind (run row12112Orientation.signs 13 0x6198819681638692917292719286728391837183815286328132) = box12112_29_gram337_run0 :=
  box12112_29_gram337_run0_eq

def box12112_29_gram337 : Tree 12 := .close 13 0x6198819681638692917292719286728391837183815286328132
private theorem box12112_29_gram337_checked : box12112_29_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram337_run (by decide +kernel)

private def box12112_29_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram336_right.bind (run row12112Orientation.signs 5 0x86738173763271327283))).map Grid.toRows)
private def box12112_29_gram338_run0 : Option (Grid 12) := box12112_29_gram338_run0Rows.map Grid.ofRows
private theorem box12112_29_gram338_run0_eq : (box12112_29_gram336_right.bind (run row12112Orientation.signs 5 0x86738173763271327283)) = box12112_29_gram338_run0 := by decide +kernel

private theorem box12112_29_gram338_run : box12112_29_gram336_right.bind (run row12112Orientation.signs 5 0x86738173763271327283) = box12112_29_gram338_run0 :=
  box12112_29_gram338_run0_eq

private def box12112_29_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram338_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram338_left : Option (Grid 12) := box12112_29_gram338_leftRows.map Grid.ofRows
private theorem box12112_29_gram338_left_eq : splitChild? row12112Orientation.signs box12112_29_gram338_run0 0 0 2 3 (59572595283871) false = box12112_29_gram338_left := by decide +kernel

private def box12112_29_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram338_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram338_right : Option (Grid 12) := box12112_29_gram338_rightRows.map Grid.ofRows
private theorem box12112_29_gram338_right_eq : splitChild? row12112Orientation.signs box12112_29_gram338_run0 0 0 2 3 (59572595283871) true = box12112_29_gram338_right := by decide +kernel

private def box12112_29_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram338_left.bind (run row12112Orientation.signs 12 0x619464816480849191869183806393628632813261322130))).map Grid.toRows)
private def box12112_29_gram339_run0 : Option (Grid 12) := box12112_29_gram339_run0Rows.map Grid.ofRows
private theorem box12112_29_gram339_run0_eq : (box12112_29_gram338_left.bind (run row12112Orientation.signs 12 0x619464816480849191869183806393628632813261322130)) = box12112_29_gram339_run0 := by decide +kernel

private theorem box12112_29_gram339_run : box12112_29_gram338_left.bind (run row12112Orientation.signs 12 0x619464816480849191869183806393628632813261322130) = box12112_29_gram339_run0 :=
  box12112_29_gram339_run0_eq

def box12112_29_gram339 : Tree 12 := .close 12 0x619464816480849191869183806393628632813261322130
private theorem box12112_29_gram339_checked : box12112_29_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram339_run (by decide +kernel)

private def box12112_29_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram338_right.bind (run row12112Orientation.signs 14 0x21988296819692868692917292719286728391838632813261322130))).map Grid.toRows)
private def box12112_29_gram340_run0 : Option (Grid 12) := box12112_29_gram340_run0Rows.map Grid.ofRows
private theorem box12112_29_gram340_run0_eq : (box12112_29_gram338_right.bind (run row12112Orientation.signs 14 0x21988296819692868692917292719286728391838632813261322130)) = box12112_29_gram340_run0 := by decide +kernel

private theorem box12112_29_gram340_run : box12112_29_gram338_right.bind (run row12112Orientation.signs 14 0x21988296819692868692917292719286728391838632813261322130) = box12112_29_gram340_run0 :=
  box12112_29_gram340_run0_eq

def box12112_29_gram340 : Tree 12 := .close 14 0x21988296819692868692917292719286728391838632813261322130
private theorem box12112_29_gram340_checked : box12112_29_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram340_run (by decide +kernel)

def box12112_29_gram338 : Tree 12 := .split 5 0x86738173763271327283 2 3 (59572595283871) box12112_29_gram339 box12112_29_gram340
private theorem box12112_29_gram338_checked : box12112_29_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram338_run box12112_29_gram338_left_eq box12112_29_gram338_right_eq box12112_29_gram339_checked box12112_29_gram340_checked

def box12112_29_gram336 : Tree 12 := .split 4 0x8673726393626132 2 8 (-130578416770590) box12112_29_gram337 box12112_29_gram338
private theorem box12112_29_gram336_checked : box12112_29_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram336_run box12112_29_gram336_left_eq box12112_29_gram336_right_eq box12112_29_gram337_checked box12112_29_gram338_checked

private def box12112_29_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram335_right.bind (run row12112Orientation.signs 5 0x76838673653261326032))).map Grid.toRows)
private def box12112_29_gram341_run0 : Option (Grid 12) := box12112_29_gram341_run0Rows.map Grid.ofRows
private theorem box12112_29_gram341_run0_eq : (box12112_29_gram335_right.bind (run row12112Orientation.signs 5 0x76838673653261326032)) = box12112_29_gram341_run0 := by decide +kernel

private theorem box12112_29_gram341_run : box12112_29_gram335_right.bind (run row12112Orientation.signs 5 0x76838673653261326032) = box12112_29_gram341_run0 :=
  box12112_29_gram341_run0_eq

private def box12112_29_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram341_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram341_left : Option (Grid 12) := box12112_29_gram341_leftRows.map Grid.ofRows
private theorem box12112_29_gram341_left_eq : splitChild? row12112Orientation.signs box12112_29_gram341_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram341_left := by decide +kernel

private def box12112_29_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram341_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram341_right : Option (Grid 12) := box12112_29_gram341_rightRows.map Grid.ofRows
private theorem box12112_29_gram341_right_eq : splitChild? row12112Orientation.signs box12112_29_gram341_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram341_right := by decide +kernel

private def box12112_29_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram341_left.bind (run row12112Orientation.signs 32 0x86418690849061988196908680639172849190714031869092869086718381634391869090659582956292719071918393627132927172859065918370637521928676837283718350828152805286328132))).map Grid.toRows)
private def box12112_29_gram342_run0 : Option (Grid 12) := box12112_29_gram342_run0Rows.map Grid.ofRows
private theorem box12112_29_gram342_run0_eq : (box12112_29_gram341_left.bind (run row12112Orientation.signs 32 0x86418690849061988196908680639172849190714031869092869086718381634391869090659582956292719071918393627132927172859065918370637521928676837283718350828152805286328132)) = box12112_29_gram342_run0 := by decide +kernel

private def box12112_29_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram342_run0.bind (run row12112Orientation.signs 9 0x864186908490619881969086806391728491))).map Grid.toRows)
private def box12112_29_gram342_run32 : Option (Grid 12) := box12112_29_gram342_run32Rows.map Grid.ofRows
private theorem box12112_29_gram342_run32_eq : (box12112_29_gram342_run0.bind (run row12112Orientation.signs 9 0x864186908490619881969086806391728491)) = box12112_29_gram342_run32 := by decide +kernel

private theorem box12112_29_gram342_run : box12112_29_gram341_left.bind (run row12112Orientation.signs 41 0x86418690849061988196908680639172849190714031869092869086718381634391869090659582956292719071918393627132927172859065918370637521928676837283718350828152805286328132) = box12112_29_gram342_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x86418690849061988196908680639172849190714031869092869086718381634391869090659582956292719071918393627132927172859065918370637521928676837283718350828152805286328132 box12112_29_gram342_run0_eq (box12112_29_gram342_run32_eq)

def box12112_29_gram342 : Tree 12 := .close 41 0x86418690849061988196908680639172849190714031869092869086718381634391869090659582956292719071918393627132927172859065918370637521928676837283718350828152805286328132
private theorem box12112_29_gram342_checked : box12112_29_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram342_run (by decide +kernel)

private def box12112_29_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram341_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b3729183b263b372b263b3729286b26381638632b3768673763272837285b16575217285))).map Grid.toRows)
private def box12112_29_gram343_run0 : Option (Grid 12) := box12112_29_gram343_run0Rows.map Grid.ofRows
private theorem box12112_29_gram343_run0_eq : (box12112_29_gram341_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b3729183b263b372b263b3729286b26381638632b3768673763272837285b16575217285)) = box12112_29_gram343_run0 := by decide +kernel

private theorem box12112_29_gram343_run : box12112_29_gram341_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b3729183b263b372b263b3729286b26381638632b3768673763272837285b16575217285) = box12112_29_gram343_run0 :=
  box12112_29_gram343_run0_eq

private def box12112_29_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram343_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram343_left : Option (Grid 12) := box12112_29_gram343_leftRows.map Grid.ofRows
private theorem box12112_29_gram343_left_eq : splitChild? row12112Orientation.signs box12112_29_gram343_run0 0 0 2 3 (59572595283871) false = box12112_29_gram343_left := by decide +kernel

private def box12112_29_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram343_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram343_right : Option (Grid 12) := box12112_29_gram343_rightRows.map Grid.ofRows
private theorem box12112_29_gram343_right_eq : splitChild? row12112Orientation.signs box12112_29_gram343_run0 0 0 2 3 (59572595283871) true = box12112_29_gram343_right := by decide +kernel

private def box12112_29_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram343_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130))).map Grid.toRows)
private def box12112_29_gram344_run0 : Option (Grid 12) := box12112_29_gram344_run0Rows.map Grid.ofRows
private theorem box12112_29_gram344_run0_eq : (box12112_29_gram343_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130)) = box12112_29_gram344_run0 := by decide +kernel

private theorem box12112_29_gram344_run : box12112_29_gram343_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130) = box12112_29_gram344_run0 :=
  box12112_29_gram344_run0_eq

def box12112_29_gram344 : Tree 12 := .close 19 0x21b7b1a5a19472839183b563b263658253825182b37293628632653281327132513292712130
private theorem box12112_29_gram344_checked : box12112_29_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram344_run (by decide +kernel)

private def box12112_29_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram343_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a1947183b563b2635182b372653251327281819672839183b2635382b372936286328132613292712130))).map Grid.toRows)
private def box12112_29_gram345_run0 : Option (Grid 12) := box12112_29_gram345_run0Rows.map Grid.ofRows
private theorem box12112_29_gram345_run0_eq : (box12112_29_gram343_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a1947183b563b2635182b372653251327281819672839183b2635382b372936286328132613292712130)) = box12112_29_gram345_run0 := by decide +kernel

private theorem box12112_29_gram345_run : box12112_29_gram343_right.bind (run row12112Orientation.signs 23 0x21b7b1a5a1947183b563b2635182b372653251327281819672839183b2635382b372936286328132613292712130) = box12112_29_gram345_run0 :=
  box12112_29_gram345_run0_eq

def box12112_29_gram345 : Tree 12 := .close 23 0x21b7b1a5a1947183b563b2635182b372653251327281819672839183b2635382b372936286328132613292712130
private theorem box12112_29_gram345_checked : box12112_29_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram345_run (by decide +kernel)

def box12112_29_gram343 : Tree 12 := .split 23 0xb263b372b263b372b263b3729183b263b372b263b3729286b26381638632b3768673763272837285b16575217285 2 3 (59572595283871) box12112_29_gram344 box12112_29_gram345
private theorem box12112_29_gram343_checked : box12112_29_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram343_run box12112_29_gram343_left_eq box12112_29_gram343_right_eq box12112_29_gram344_checked box12112_29_gram345_checked

def box12112_29_gram341 : Tree 12 := .split 5 0x76838673653261326032 2 8 (-130578416770590) box12112_29_gram342 box12112_29_gram343
private theorem box12112_29_gram341_checked : box12112_29_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram341_run box12112_29_gram341_left_eq box12112_29_gram341_right_eq box12112_29_gram342_checked box12112_29_gram343_checked

def box12112_29_gram335 : Tree 12 := .split 9 0x503275217283506286326532513260322130 3 6 (-13858654528021) box12112_29_gram336 box12112_29_gram341
private theorem box12112_29_gram335_checked : box12112_29_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram335_run box12112_29_gram335_left_eq box12112_29_gram335_right_eq box12112_29_gram336_checked box12112_29_gram341_checked

private def box12112_29_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram334_right.bind (run row12112Orientation.signs 15 0x927172859183936276329271752192867283718381528632813251322130))).map Grid.toRows)
private def box12112_29_gram346_run0 : Option (Grid 12) := box12112_29_gram346_run0Rows.map Grid.ofRows
private theorem box12112_29_gram346_run0_eq : (box12112_29_gram334_right.bind (run row12112Orientation.signs 15 0x927172859183936276329271752192867283718381528632813251322130)) = box12112_29_gram346_run0 := by decide +kernel

private theorem box12112_29_gram346_run : box12112_29_gram334_right.bind (run row12112Orientation.signs 15 0x927172859183936276329271752192867283718381528632813251322130) = box12112_29_gram346_run0 :=
  box12112_29_gram346_run0_eq

private def box12112_29_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram346_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
private def box12112_29_gram346_left : Option (Grid 12) := box12112_29_gram346_leftRows.map Grid.ofRows
private theorem box12112_29_gram346_left_eq : splitChild? row12112Orientation.signs box12112_29_gram346_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram346_left := by decide +kernel

private def box12112_29_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram346_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
private def box12112_29_gram346_right : Option (Grid 12) := box12112_29_gram346_rightRows.map Grid.ofRows
private theorem box12112_29_gram346_right_eq : splitChild? row12112Orientation.signs box12112_29_gram346_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram346_right := by decide +kernel

private def box12112_29_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram346_left.bind (run row12112Orientation.signs 4 0x8032829692868632))).map Grid.toRows)
private def box12112_29_gram347_run0 : Option (Grid 12) := box12112_29_gram347_run0Rows.map Grid.ofRows
private theorem box12112_29_gram347_run0_eq : (box12112_29_gram346_left.bind (run row12112Orientation.signs 4 0x8032829692868632)) = box12112_29_gram347_run0 := by decide +kernel

private theorem box12112_29_gram347_run : box12112_29_gram346_left.bind (run row12112Orientation.signs 4 0x8032829692868632) = box12112_29_gram347_run0 :=
  box12112_29_gram347_run0_eq

def box12112_29_gram347 : Tree 12 := .close 4 0x8032829692868632
private theorem box12112_29_gram347_checked : box12112_29_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram347_run (by decide +kernel)

private def box12112_29_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram346_right.bind (run row12112Orientation.signs 19 0x8096908686329071869082967183706390628632813290719031829692867683867370636032))).map Grid.toRows)
private def box12112_29_gram348_run0 : Option (Grid 12) := box12112_29_gram348_run0Rows.map Grid.ofRows
private theorem box12112_29_gram348_run0_eq : (box12112_29_gram346_right.bind (run row12112Orientation.signs 19 0x8096908686329071869082967183706390628632813290719031829692867683867370636032)) = box12112_29_gram348_run0 := by decide +kernel

private theorem box12112_29_gram348_run : box12112_29_gram346_right.bind (run row12112Orientation.signs 19 0x8096908686329071869082967183706390628632813290719031829692867683867370636032) = box12112_29_gram348_run0 :=
  box12112_29_gram348_run0_eq

def box12112_29_gram348 : Tree 12 := .close 19 0x8096908686329071869082967183706390628632813290719031829692867683867370636032
private theorem box12112_29_gram348_checked : box12112_29_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram348_run (by decide +kernel)

def box12112_29_gram346 : Tree 12 := .split 15 0x927172859183936276329271752192867283718381528632813251322130 3 6 (-13858654528021) box12112_29_gram347 box12112_29_gram348
private theorem box12112_29_gram346_checked : box12112_29_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram346_run box12112_29_gram346_left_eq box12112_29_gram346_right_eq box12112_29_gram347_checked box12112_29_gram348_checked

def box12112_29_gram334 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram335 box12112_29_gram346
private theorem box12112_29_gram334_checked : box12112_29_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram334_run box12112_29_gram334_left_eq box12112_29_gram334_right_eq box12112_29_gram335_checked box12112_29_gram346_checked

def box12112_29_gram332 : Tree 12 := .split 7 0x9362927186737263516265326132 2 8 (-141828560338007) box12112_29_gram333 box12112_29_gram334
private theorem box12112_29_gram332_checked : box12112_29_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram332_run box12112_29_gram332_left_eq box12112_29_gram332_right_eq box12112_29_gram333_checked box12112_29_gram334_checked

private def box12112_29_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram331_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032))).map Grid.toRows)
private def box12112_29_gram349_run0 : Option (Grid 12) := box12112_29_gram349_run0Rows.map Grid.ofRows
private theorem box12112_29_gram349_run0_eq : (box12112_29_gram331_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032)) = box12112_29_gram349_run0 := by decide +kernel

private theorem box12112_29_gram349_run : box12112_29_gram331_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032) = box12112_29_gram349_run0 :=
  box12112_29_gram349_run0_eq

private def box12112_29_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram349_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram349_left : Option (Grid 12) := box12112_29_gram349_leftRows.map Grid.ofRows
private theorem box12112_29_gram349_left_eq : splitChild? row12112Orientation.signs box12112_29_gram349_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram349_left := by decide +kernel

private def box12112_29_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram349_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram349_right : Option (Grid 12) := box12112_29_gram349_rightRows.map Grid.ofRows
private theorem box12112_29_gram349_right_eq : splitChild? row12112Orientation.signs box12112_29_gram349_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram349_right := by decide +kernel

private def box12112_29_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram349_left.bind (run row12112Orientation.signs 5 0x72857521928672838632))).map Grid.toRows)
private def box12112_29_gram350_run0 : Option (Grid 12) := box12112_29_gram350_run0Rows.map Grid.ofRows
private theorem box12112_29_gram350_run0_eq : (box12112_29_gram349_left.bind (run row12112Orientation.signs 5 0x72857521928672838632)) = box12112_29_gram350_run0 := by decide +kernel

private theorem box12112_29_gram350_run : box12112_29_gram349_left.bind (run row12112Orientation.signs 5 0x72857521928672838632) = box12112_29_gram350_run0 :=
  box12112_29_gram350_run0_eq

private def box12112_29_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram350_run0 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram350_left : Option (Grid 12) := box12112_29_gram350_leftRows.map Grid.ofRows
private theorem box12112_29_gram350_left_eq : splitChild? row12112Orientation.signs box12112_29_gram350_run0 0 0 2 3 (65621689407878) false = box12112_29_gram350_left := by decide +kernel

private def box12112_29_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram350_run0 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram350_right : Option (Grid 12) := box12112_29_gram350_rightRows.map Grid.ofRows
private theorem box12112_29_gram350_right_eq : splitChild? row12112Orientation.signs box12112_29_gram350_run0 0 0 2 3 (65621689407878) true = box12112_29_gram350_right := by decide +kernel

private def box12112_29_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram350_left.bind (run row12112Orientation.signs 32 0x809686326032907132986098829692869086918393627032927190718231903192867285728391837183936281528052863275328132513270326032503292712130))).map Grid.toRows)
private def box12112_29_gram351_run0 : Option (Grid 12) := box12112_29_gram351_run0Rows.map Grid.ofRows
private theorem box12112_29_gram351_run0_eq : (box12112_29_gram350_left.bind (run row12112Orientation.signs 32 0x809686326032907132986098829692869086918393627032927190718231903192867285728391837183936281528052863275328132513270326032503292712130)) = box12112_29_gram351_run0 := by decide +kernel

private def box12112_29_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram351_run0.bind (run row12112Orientation.signs 1 0x8096))).map Grid.toRows)
private def box12112_29_gram351_run32 : Option (Grid 12) := box12112_29_gram351_run32Rows.map Grid.ofRows
private theorem box12112_29_gram351_run32_eq : (box12112_29_gram351_run0.bind (run row12112Orientation.signs 1 0x8096)) = box12112_29_gram351_run32 := by decide +kernel

private theorem box12112_29_gram351_run : box12112_29_gram350_left.bind (run row12112Orientation.signs 33 0x809686326032907132986098829692869086918393627032927190718231903192867285728391837183936281528052863275328132513270326032503292712130) = box12112_29_gram351_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x809686326032907132986098829692869086918393627032927190718231903192867285728391837183936281528052863275328132513270326032503292712130 box12112_29_gram351_run0_eq (box12112_29_gram351_run32_eq)

def box12112_29_gram351 : Tree 12 := .close 33 0x809686326032907132986098829692869086918393627032927190718231903192867285728391837183936281528052863275328132513270326032503292712130
private theorem box12112_29_gram351_checked : box12112_29_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram350_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram351_run (by decide +kernel)

private def box12112_29_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram350_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram352_run0 : Option (Grid 12) := box12112_29_gram352_run0Rows.map Grid.ofRows
private theorem box12112_29_gram352_run0_eq : (box12112_29_gram350_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram352_run0 := by decide +kernel

private theorem box12112_29_gram352_run : box12112_29_gram350_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram352_run0 :=
  box12112_29_gram352_run0_eq

def box12112_29_gram352 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram352_checked : box12112_29_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram350_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram352_run (by decide +kernel)

def box12112_29_gram350 : Tree 12 := .split 5 0x72857521928672838632 2 3 (65621689407878) box12112_29_gram351 box12112_29_gram352
private theorem box12112_29_gram350_checked : box12112_29_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram350_run box12112_29_gram350_left_eq box12112_29_gram350_right_eq box12112_29_gram351_checked box12112_29_gram352_checked

private theorem box12112_29_gram353_run : box12112_29_gram349_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram349_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram349_right

private def box12112_29_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram349_right 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram353_left : Option (Grid 12) := box12112_29_gram353_leftRows.map Grid.ofRows
private theorem box12112_29_gram353_left_eq : splitChild? row12112Orientation.signs box12112_29_gram349_right 0 0 2 3 (65621689407878) false = box12112_29_gram353_left := by decide +kernel

private def box12112_29_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram349_right 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram353_right : Option (Grid 12) := box12112_29_gram353_rightRows.map Grid.ofRows
private theorem box12112_29_gram353_right_eq : splitChild? row12112Orientation.signs box12112_29_gram349_right 0 0 2 3 (65621689407878) true = box12112_29_gram353_right := by decide +kernel

private def box12112_29_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram353_left.bind (run row12112Orientation.signs 7 0x752172857521b165728351322130))).map Grid.toRows)
private def box12112_29_gram354_run0 : Option (Grid 12) := box12112_29_gram354_run0Rows.map Grid.ofRows
private theorem box12112_29_gram354_run0_eq : (box12112_29_gram353_left.bind (run row12112Orientation.signs 7 0x752172857521b165728351322130)) = box12112_29_gram354_run0 := by decide +kernel

private theorem box12112_29_gram354_run : box12112_29_gram353_left.bind (run row12112Orientation.signs 7 0x752172857521b165728351322130) = box12112_29_gram354_run0 :=
  box12112_29_gram354_run0_eq

private def box12112_29_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram354_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram354_left : Option (Grid 12) := box12112_29_gram354_leftRows.map Grid.ofRows
private theorem box12112_29_gram354_left_eq : splitChild? row12112Orientation.signs box12112_29_gram354_run0 0 0 3 6 (9634827184666) false = box12112_29_gram354_left := by decide +kernel

private def box12112_29_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram354_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram354_right : Option (Grid 12) := box12112_29_gram354_rightRows.map Grid.ofRows
private theorem box12112_29_gram354_right_eq : splitChild? row12112Orientation.signs box12112_29_gram354_run0 0 0 3 6 (9634827184666) true = box12112_29_gram354_right := by decide +kernel

private def box12112_29_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram354_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_29_gram355_run0 : Option (Grid 12) := box12112_29_gram355_run0Rows.map Grid.ofRows
private theorem box12112_29_gram355_run0_eq : (box12112_29_gram354_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_29_gram355_run0 := by decide +kernel

private theorem box12112_29_gram355_run : box12112_29_gram354_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_29_gram355_run0 :=
  box12112_29_gram355_run0_eq

private def box12112_29_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram355_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram355_left : Option (Grid 12) := box12112_29_gram355_leftRows.map Grid.ofRows
private theorem box12112_29_gram355_left_eq : splitChild? row12112Orientation.signs box12112_29_gram355_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram355_left := by decide +kernel

private def box12112_29_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram355_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram355_right : Option (Grid 12) := box12112_29_gram355_rightRows.map Grid.ofRows
private theorem box12112_29_gram355_right_eq : splitChild? row12112Orientation.signs box12112_29_gram355_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram355_right := by decide +kernel

private def box12112_29_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram355_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_29_gram356_run0 : Option (Grid 12) := box12112_29_gram356_run0Rows.map Grid.ofRows
private theorem box12112_29_gram356_run0_eq : (box12112_29_gram355_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_29_gram356_run0 := by decide +kernel

private theorem box12112_29_gram356_run : box12112_29_gram355_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_29_gram356_run0 :=
  box12112_29_gram356_run0_eq

private def box12112_29_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram356_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram356_left : Option (Grid 12) := box12112_29_gram356_leftRows.map Grid.ofRows
private theorem box12112_29_gram356_left_eq : splitChild? row12112Orientation.signs box12112_29_gram356_run0 0 0 2 3 (59572595283871) false = box12112_29_gram356_left := by decide +kernel

private def box12112_29_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram356_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram356_right : Option (Grid 12) := box12112_29_gram356_rightRows.map Grid.ofRows
private theorem box12112_29_gram356_right_eq : splitChild? row12112Orientation.signs box12112_29_gram356_run0 0 0 2 3 (59572595283871) true = box12112_29_gram356_right := by decide +kernel

private def box12112_29_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram356_left.bind (run row12112Orientation.signs 32 0x619464816480819691838163936284919271869091839362906290719286918370639362906286528152805286327632653281327132613251326032503292712130))).map Grid.toRows)
private def box12112_29_gram357_run0 : Option (Grid 12) := box12112_29_gram357_run0Rows.map Grid.ofRows
private theorem box12112_29_gram357_run0_eq : (box12112_29_gram356_left.bind (run row12112Orientation.signs 32 0x619464816480819691838163936284919271869091839362906290719286918370639362906286528152805286327632653281327132613251326032503292712130)) = box12112_29_gram357_run0 := by decide +kernel

private def box12112_29_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram357_run0.bind (run row12112Orientation.signs 1 0x6194))).map Grid.toRows)
private def box12112_29_gram357_run32 : Option (Grid 12) := box12112_29_gram357_run32Rows.map Grid.ofRows
private theorem box12112_29_gram357_run32_eq : (box12112_29_gram357_run0.bind (run row12112Orientation.signs 1 0x6194)) = box12112_29_gram357_run32 := by decide +kernel

private theorem box12112_29_gram357_run : box12112_29_gram356_left.bind (run row12112Orientation.signs 33 0x619464816480819691838163936284919271869091839362906290719286918370639362906286528152805286327632653281327132613251326032503292712130) = box12112_29_gram357_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x619464816480819691838163936284919271869091839362906290719286918370639362906286528152805286327632653281327132613251326032503292712130 box12112_29_gram357_run0_eq (box12112_29_gram357_run32_eq)

def box12112_29_gram357 : Tree 12 := .close 33 0x619464816480819691838163936284919271869091839362906290719286918370639362906286528152805286327632653281327132613251326032503292712130
private theorem box12112_29_gram357_checked : box12112_29_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram356_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram357_run (by decide +kernel)

private def box12112_29_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram356_right.bind (run row12112Orientation.signs 14 0x81968163869292719286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_29_gram358_run0 : Option (Grid 12) := box12112_29_gram358_run0Rows.map Grid.ofRows
private theorem box12112_29_gram358_run0_eq : (box12112_29_gram356_right.bind (run row12112Orientation.signs 14 0x81968163869292719286728391839362863281327132613292712130)) = box12112_29_gram358_run0 := by decide +kernel

private theorem box12112_29_gram358_run : box12112_29_gram356_right.bind (run row12112Orientation.signs 14 0x81968163869292719286728391839362863281327132613292712130) = box12112_29_gram358_run0 :=
  box12112_29_gram358_run0_eq

def box12112_29_gram358 : Tree 12 := .close 14 0x81968163869292719286728391839362863281327132613292712130
private theorem box12112_29_gram358_checked : box12112_29_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram358_run (by decide +kernel)

def box12112_29_gram356 : Tree 12 := .split 3 0x728575217283 2 3 (59572595283871) box12112_29_gram357 box12112_29_gram358
private theorem box12112_29_gram356_checked : box12112_29_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram355_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram356_run box12112_29_gram356_left_eq box12112_29_gram356_right_eq box12112_29_gram357_checked box12112_29_gram358_checked

private def box12112_29_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram355_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382))).map Grid.toRows)
private def box12112_29_gram359_run0 : Option (Grid 12) := box12112_29_gram359_run0Rows.map Grid.ofRows
private theorem box12112_29_gram359_run0_eq : (box12112_29_gram355_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382)) = box12112_29_gram359_run0 := by decide +kernel

private theorem box12112_29_gram359_run : box12112_29_gram355_right.bind (run row12112Orientation.signs 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382) = box12112_29_gram359_run0 :=
  box12112_29_gram359_run0_eq

private def box12112_29_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram359_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram359_left : Option (Grid 12) := box12112_29_gram359_leftRows.map Grid.ofRows
private theorem box12112_29_gram359_left_eq : splitChild? row12112Orientation.signs box12112_29_gram359_run0 0 0 2 3 (59572595283871) false = box12112_29_gram359_left := by decide +kernel

private def box12112_29_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram359_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram359_right : Option (Grid 12) := box12112_29_gram359_rightRows.map Grid.ofRows
private theorem box12112_29_gram359_right_eq : splitChild? row12112Orientation.signs box12112_29_gram359_run0 0 0 2 3 (59572595283871) true = box12112_29_gram359_right := by decide +kernel

private def box12112_29_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram359_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_29_gram360_run0 : Option (Grid 12) := box12112_29_gram360_run0Rows.map Grid.ofRows
private theorem box12112_29_gram360_run0_eq : (box12112_29_gram359_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130)) = box12112_29_gram360_run0 := by decide +kernel

private theorem box12112_29_gram360_run : box12112_29_gram359_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130) = box12112_29_gram360_run0 :=
  box12112_29_gram360_run0_eq

def box12112_29_gram360 : Tree 12 := .close 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130
private theorem box12112_29_gram360_checked : box12112_29_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram360_run (by decide +kernel)

private def box12112_29_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram359_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram361_run0 : Option (Grid 12) := box12112_29_gram361_run0Rows.map Grid.ofRows
private theorem box12112_29_gram361_run0_eq : (box12112_29_gram359_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563518293626532b1328132513292712130)) = box12112_29_gram361_run0 := by decide +kernel

private theorem box12112_29_gram361_run : box12112_29_gram359_right.bind (run row12112Orientation.signs 17 0xb1a2a152a2b1a25151bab1a5a1949183b563518293626532b1328132513292712130) = box12112_29_gram361_run0 :=
  box12112_29_gram361_run0_eq

def box12112_29_gram361 : Tree 12 := .close 17 0xb1a2a152a2b1a25151bab1a5a1949183b563518293626532b1328132513292712130
private theorem box12112_29_gram361_checked : box12112_29_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram361_run (by decide +kernel)

def box12112_29_gram359 : Tree 12 := .split 19 0xb372b263b372b263b372b263b372b2638163b37286328673b263763272837285752172855382 2 3 (59572595283871) box12112_29_gram360 box12112_29_gram361
private theorem box12112_29_gram359_checked : box12112_29_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram355_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram359_run box12112_29_gram359_left_eq box12112_29_gram359_right_eq box12112_29_gram360_checked box12112_29_gram361_checked

def box12112_29_gram355 : Tree 12 := .split 1 0x6132 2 8 (-130578416770590) box12112_29_gram356 box12112_29_gram359
private theorem box12112_29_gram355_checked : box12112_29_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram354_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram355_run box12112_29_gram355_left_eq box12112_29_gram355_right_eq box12112_29_gram356_checked box12112_29_gram359_checked

private def box12112_29_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram354_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_29_gram362_run0 : Option (Grid 12) := box12112_29_gram362_run0Rows.map Grid.ofRows
private theorem box12112_29_gram362_run0_eq : (box12112_29_gram354_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_29_gram362_run0 := by decide +kernel

private theorem box12112_29_gram362_run : box12112_29_gram354_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_29_gram362_run0 :=
  box12112_29_gram362_run0_eq

private def box12112_29_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram362_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram362_left : Option (Grid 12) := box12112_29_gram362_leftRows.map Grid.ofRows
private theorem box12112_29_gram362_left_eq : splitChild? row12112Orientation.signs box12112_29_gram362_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram362_left := by decide +kernel

private def box12112_29_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram362_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram362_right : Option (Grid 12) := box12112_29_gram362_rightRows.map Grid.ofRows
private theorem box12112_29_gram362_right_eq : splitChild? row12112Orientation.signs box12112_29_gram362_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram362_right := by decide +kernel

private def box12112_29_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram362_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752171327285a1949183b263936292717521b387728572837183b863815286328132))).map Grid.toRows)
private def box12112_29_gram363_run0 : Option (Grid 12) := box12112_29_gram363_run0Rows.map Grid.ofRows
private theorem box12112_29_gram363_run0_eq : (box12112_29_gram362_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752171327285a1949183b263936292717521b387728572837183b863815286328132)) = box12112_29_gram363_run0 := by decide +kernel

private def box12112_29_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram363_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_29_gram363_run32 : Option (Grid 12) := box12112_29_gram363_run32Rows.map Grid.ofRows
private theorem box12112_29_gram363_run32_eq : (box12112_29_gram363_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_29_gram363_run32 := by decide +kernel

private theorem box12112_29_gram363_run : box12112_29_gram362_left.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752171327285a1949183b263936292717521b387728572837183b863815286328132) = box12112_29_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752171327285a1949183b263936292717521b387728572837183b863815286328132 box12112_29_gram363_run0_eq (box12112_29_gram363_run32_eq)

private def box12112_29_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram363_run32 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram363_left : Option (Grid 12) := box12112_29_gram363_leftRows.map Grid.ofRows
private theorem box12112_29_gram363_left_eq : splitChild? row12112Orientation.signs box12112_29_gram363_run32 0 0 2 3 (59572595283871) false = box12112_29_gram363_left := by decide +kernel

private def box12112_29_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram363_run32 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram363_right : Option (Grid 12) := box12112_29_gram363_rightRows.map Grid.ofRows
private theorem box12112_29_gram363_right_eq : splitChild? row12112Orientation.signs box12112_29_gram363_run32 0 0 2 3 (59572595283871) true = box12112_29_gram363_right := by decide +kernel

private def box12112_29_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram363_left.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5b563b263b372b13243914031b321b1a5b563b2634253b3729362439192715461b321b1a572839183b563b263b372b17293626532813271326132513292712130))).map Grid.toRows)
private def box12112_29_gram364_run0 : Option (Grid 12) := box12112_29_gram364_run0Rows.map Grid.ofRows
private theorem box12112_29_gram364_run0_eq : (box12112_29_gram363_left.bind (run row12112Orientation.signs 32 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5b563b263b372b13243914031b321b1a5b563b2634253b3729362439192715461b321b1a572839183b563b263b372b17293626532813271326132513292712130)) = box12112_29_gram364_run0 := by decide +kernel

private def box12112_29_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram364_run0.bind (run row12112Orientation.signs 12 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5))).map Grid.toRows)
private def box12112_29_gram364_run32 : Option (Grid 12) := box12112_29_gram364_run32Rows.map Grid.ofRows
private theorem box12112_29_gram364_run32_eq : (box12112_29_gram364_run0.bind (run row12112Orientation.signs 12 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5)) = box12112_29_gram364_run32 := by decide +kernel

private theorem box12112_29_gram364_run : box12112_29_gram363_left.bind (run row12112Orientation.signs 44 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5b563b263b372b13243914031b321b1a5b563b2634253b3729362439192715461b321b1a572839183b563b263b372b17293626532813271326132513292712130) = box12112_29_gram364_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5b563b263b372b13243914031b321b1a5b563b2634253b3729362439192715461b321b1a572839183b563b263b372b17293626532813271326132513292712130 box12112_29_gram364_run0_eq (box12112_29_gram364_run32_eq)

def box12112_29_gram364 : Tree 12 := .close 44 0x51bab1a4b563b372a152b432b132a2b1b32143214210b1a5b563b263b372b13243914031b321b1a5b563b2634253b3729362439192715461b321b1a572839183b563b263b372b17293626532813271326132513292712130
private theorem box12112_29_gram364_checked : box12112_29_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram363_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram364_run (by decide +kernel)

private def box12112_29_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram363_right.bind (run row12112Orientation.signs 23 0x86918641619881969183869293628491927192867283918371838673936281528632763281326132513292712130))).map Grid.toRows)
private def box12112_29_gram365_run0 : Option (Grid 12) := box12112_29_gram365_run0Rows.map Grid.ofRows
private theorem box12112_29_gram365_run0_eq : (box12112_29_gram363_right.bind (run row12112Orientation.signs 23 0x86918641619881969183869293628491927192867283918371838673936281528632763281326132513292712130)) = box12112_29_gram365_run0 := by decide +kernel

private theorem box12112_29_gram365_run : box12112_29_gram363_right.bind (run row12112Orientation.signs 23 0x86918641619881969183869293628491927192867283918371838673936281528632763281326132513292712130) = box12112_29_gram365_run0 :=
  box12112_29_gram365_run0_eq

def box12112_29_gram365 : Tree 12 := .close 23 0x86918641619881969183869293628491927192867283918371838673936281528632763281326132513292712130
private theorem box12112_29_gram365_checked : box12112_29_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram363_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram365_run (by decide +kernel)

def box12112_29_gram363 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3727285b263b372752171327285a1949183b263936292717521b387728572837183b863815286328132 2 3 (59572595283871) box12112_29_gram364 box12112_29_gram365
private theorem box12112_29_gram363_checked : box12112_29_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram362_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram363_run box12112_29_gram363_left_eq box12112_29_gram363_right_eq box12112_29_gram364_checked box12112_29_gram365_checked

private def box12112_29_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram362_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b2638163b37286328673b2637632713272837285752172855382))).map Grid.toRows)
private def box12112_29_gram366_run0 : Option (Grid 12) := box12112_29_gram366_run0Rows.map Grid.ofRows
private theorem box12112_29_gram366_run0_eq : (box12112_29_gram362_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b2638163b37286328673b2637632713272837285752172855382)) = box12112_29_gram366_run0 := by decide +kernel

private theorem box12112_29_gram366_run : box12112_29_gram362_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b2638163b37286328673b2637632713272837285752172855382) = box12112_29_gram366_run0 :=
  box12112_29_gram366_run0_eq

private def box12112_29_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram366_run0 0 0 2 3 (59572595283871) false).map Grid.toRows)
private def box12112_29_gram366_left : Option (Grid 12) := box12112_29_gram366_leftRows.map Grid.ofRows
private theorem box12112_29_gram366_left_eq : splitChild? row12112Orientation.signs box12112_29_gram366_run0 0 0 2 3 (59572595283871) false = box12112_29_gram366_left := by decide +kernel

private def box12112_29_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram366_run0 0 0 2 3 (59572595283871) true).map Grid.toRows)
private def box12112_29_gram366_right : Option (Grid 12) := box12112_29_gram366_rightRows.map Grid.ofRows
private theorem box12112_29_gram366_right_eq : splitChild? row12112Orientation.signs box12112_29_gram366_run0 0 0 2 3 (59572595283871) true = box12112_29_gram366_right := by decide +kernel

private def box12112_29_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram366_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram367_run0 : Option (Grid 12) := box12112_29_gram367_run0Rows.map Grid.ofRows
private theorem box12112_29_gram367_run0_eq : (box12112_29_gram366_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_29_gram367_run0 := by decide +kernel

private theorem box12112_29_gram367_run : box12112_29_gram366_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_29_gram367_run0 :=
  box12112_29_gram367_run0_eq

def box12112_29_gram367 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_29_gram367_checked : box12112_29_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram367_run (by decide +kernel)

private def box12112_29_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram366_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_29_gram368_run0 : Option (Grid 12) := box12112_29_gram368_run0Rows.map Grid.ofRows
private theorem box12112_29_gram368_run0_eq : (box12112_29_gram366_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563518293626532b1328132513292712130)) = box12112_29_gram368_run0 := by decide +kernel

private theorem box12112_29_gram368_run : box12112_29_gram366_right.bind (run row12112Orientation.signs 13 0x51bab1a5a1949183b563518293626532b1328132513292712130) = box12112_29_gram368_run0 :=
  box12112_29_gram368_run0_eq

def box12112_29_gram368 : Tree 12 := .close 13 0x51bab1a5a1949183b563518293626532b1328132513292712130
private theorem box12112_29_gram368_checked : box12112_29_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram368_run (by decide +kernel)

def box12112_29_gram366 : Tree 12 := .split 19 0xb263b372b263b372b263b372b2638163b37286328673b2637632713272837285752172855382 2 3 (59572595283871) box12112_29_gram367 box12112_29_gram368
private theorem box12112_29_gram366_checked : box12112_29_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram362_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram366_run box12112_29_gram366_left_eq box12112_29_gram366_right_eq box12112_29_gram367_checked box12112_29_gram368_checked

def box12112_29_gram362 : Tree 12 := .split 1 0x6132 2 8 (-130578416770590) box12112_29_gram363 box12112_29_gram366
private theorem box12112_29_gram362_checked : box12112_29_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram362_run box12112_29_gram362_left_eq box12112_29_gram362_right_eq box12112_29_gram363_checked box12112_29_gram366_checked

def box12112_29_gram354 : Tree 12 := .split 7 0x752172857521b165728351322130 3 6 (9634827184666) box12112_29_gram355 box12112_29_gram362
private theorem box12112_29_gram354_checked : box12112_29_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram354_run box12112_29_gram354_left_eq box12112_29_gram354_right_eq box12112_29_gram355_checked box12112_29_gram362_checked

private def box12112_29_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram353_right.bind (run row12112Orientation.signs 8 0x92717521728372634253813251322130))).map Grid.toRows)
private def box12112_29_gram369_run0 : Option (Grid 12) := box12112_29_gram369_run0Rows.map Grid.ofRows
private theorem box12112_29_gram369_run0_eq : (box12112_29_gram353_right.bind (run row12112Orientation.signs 8 0x92717521728372634253813251322130)) = box12112_29_gram369_run0 := by decide +kernel

private theorem box12112_29_gram369_run : box12112_29_gram353_right.bind (run row12112Orientation.signs 8 0x92717521728372634253813251322130) = box12112_29_gram369_run0 :=
  box12112_29_gram369_run0_eq

private def box12112_29_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram369_run0 0 0 3 6 (9634827184666) false).map Grid.toRows)
private def box12112_29_gram369_left : Option (Grid 12) := box12112_29_gram369_leftRows.map Grid.ofRows
private theorem box12112_29_gram369_left_eq : splitChild? row12112Orientation.signs box12112_29_gram369_run0 0 0 3 6 (9634827184666) false = box12112_29_gram369_left := by decide +kernel

private def box12112_29_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram369_run0 0 0 3 6 (9634827184666) true).map Grid.toRows)
private def box12112_29_gram369_right : Option (Grid 12) := box12112_29_gram369_rightRows.map Grid.ofRows
private theorem box12112_29_gram369_right_eq : splitChild? row12112Orientation.signs box12112_29_gram369_run0 0 0 3 6 (9634827184666) true = box12112_29_gram369_right := by decide +kernel

private def box12112_29_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram369_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032))).map Grid.toRows)
private def box12112_29_gram370_run0 : Option (Grid 12) := box12112_29_gram370_run0Rows.map Grid.ofRows
private theorem box12112_29_gram370_run0_eq : (box12112_29_gram369_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032)) = box12112_29_gram370_run0 := by decide +kernel

private theorem box12112_29_gram370_run : box12112_29_gram369_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032) = box12112_29_gram370_run0 :=
  box12112_29_gram370_run0_eq

private def box12112_29_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram370_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram370_left : Option (Grid 12) := box12112_29_gram370_leftRows.map Grid.ofRows
private theorem box12112_29_gram370_left_eq : splitChild? row12112Orientation.signs box12112_29_gram370_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram370_left := by decide +kernel

private def box12112_29_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram370_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram370_right : Option (Grid 12) := box12112_29_gram370_rightRows.map Grid.ofRows
private theorem box12112_29_gram370_right_eq : splitChild? row12112Orientation.signs box12112_29_gram370_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram370_right := by decide +kernel

private def box12112_29_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram370_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_29_gram371_run0 : Option (Grid 12) := box12112_29_gram371_run0Rows.map Grid.ofRows
private theorem box12112_29_gram371_run0_eq : (box12112_29_gram370_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_29_gram371_run0 := by decide +kernel

private theorem box12112_29_gram371_run : box12112_29_gram370_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_29_gram371_run0 :=
  box12112_29_gram371_run0_eq

def box12112_29_gram371 : Tree 12 := .close 3 0x829692868632
private theorem box12112_29_gram371_checked : box12112_29_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram371_run (by decide +kernel)

private def box12112_29_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram370_right.bind (run row12112Orientation.signs 3 0x907190317285))).map Grid.toRows)
private def box12112_29_gram372_run0 : Option (Grid 12) := box12112_29_gram372_run0Rows.map Grid.ofRows
private theorem box12112_29_gram372_run0_eq : (box12112_29_gram370_right.bind (run row12112Orientation.signs 3 0x907190317285)) = box12112_29_gram372_run0 := by decide +kernel

private theorem box12112_29_gram372_run : box12112_29_gram370_right.bind (run row12112Orientation.signs 3 0x907190317285) = box12112_29_gram372_run0 :=
  box12112_29_gram372_run0_eq

private def box12112_29_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram372_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram372_left : Option (Grid 12) := box12112_29_gram372_leftRows.map Grid.ofRows
private theorem box12112_29_gram372_left_eq : splitChild? row12112Orientation.signs box12112_29_gram372_run0 0 0 2 3 (71670783531884) false = box12112_29_gram372_left := by decide +kernel

private def box12112_29_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram372_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram372_right : Option (Grid 12) := box12112_29_gram372_rightRows.map Grid.ofRows
private theorem box12112_29_gram372_right_eq : splitChild? row12112Orientation.signs box12112_29_gram372_run0 0 0 2 3 (71670783531884) true = box12112_29_gram372_right := by decide +kernel

private def box12112_29_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram372_left.bind (run row12112Orientation.signs 32 0x619881966194648386928491927143219286918371838163938293624391927186904210928672839183938293629062865281528052863265328132713261326032503292712130))).map Grid.toRows)
private def box12112_29_gram373_run0 : Option (Grid 12) := box12112_29_gram373_run0Rows.map Grid.ofRows
private theorem box12112_29_gram373_run0_eq : (box12112_29_gram372_left.bind (run row12112Orientation.signs 32 0x619881966194648386928491927143219286918371838163938293624391927186904210928672839183938293629062865281528052863265328132713261326032503292712130)) = box12112_29_gram373_run0 := by decide +kernel

private def box12112_29_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram373_run0.bind (run row12112Orientation.signs 4 0x6198819661946483))).map Grid.toRows)
private def box12112_29_gram373_run32 : Option (Grid 12) := box12112_29_gram373_run32Rows.map Grid.ofRows
private theorem box12112_29_gram373_run32_eq : (box12112_29_gram373_run0.bind (run row12112Orientation.signs 4 0x6198819661946483)) = box12112_29_gram373_run32 := by decide +kernel

private theorem box12112_29_gram373_run : box12112_29_gram372_left.bind (run row12112Orientation.signs 36 0x619881966194648386928491927143219286918371838163938293624391927186904210928672839183938293629062865281528052863265328132713261326032503292712130) = box12112_29_gram373_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619881966194648386928491927143219286918371838163938293624391927186904210928672839183938293629062865281528052863265328132713261326032503292712130 box12112_29_gram373_run0_eq (box12112_29_gram373_run32_eq)

def box12112_29_gram373 : Tree 12 := .close 36 0x619881966194648386928491927143219286918371838163938293624391927186904210928672839183938293629062865281528052863265328132713261326032503292712130
private theorem box12112_29_gram373_checked : box12112_29_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram373_run (by decide +kernel)

private def box12112_29_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram372_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_29_gram374_run0 : Option (Grid 12) := box12112_29_gram374_run0Rows.map Grid.ofRows
private theorem box12112_29_gram374_run0_eq : (box12112_29_gram372_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_29_gram374_run0 := by decide +kernel

private theorem box12112_29_gram374_run : box12112_29_gram372_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_29_gram374_run0 :=
  box12112_29_gram374_run0_eq

def box12112_29_gram374 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_29_gram374_checked : box12112_29_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram372_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram374_run (by decide +kernel)

def box12112_29_gram372 : Tree 12 := .split 3 0x907190317285 2 3 (71670783531884) box12112_29_gram373 box12112_29_gram374
private theorem box12112_29_gram372_checked : box12112_29_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram370_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram372_run box12112_29_gram372_left_eq box12112_29_gram372_right_eq box12112_29_gram373_checked box12112_29_gram374_checked

def box12112_29_gram370 : Tree 12 := .split 7 0x7063927176839183936286326032 2 8 (-130578416770590) box12112_29_gram371 box12112_29_gram372
private theorem box12112_29_gram370_checked : box12112_29_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram370_run box12112_29_gram370_left_eq box12112_29_gram370_right_eq box12112_29_gram371_checked box12112_29_gram372_checked

private def box12112_29_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram369_right.bind (run row12112Orientation.signs 3 0x867393626132))).map Grid.toRows)
private def box12112_29_gram375_run0 : Option (Grid 12) := box12112_29_gram375_run0Rows.map Grid.ofRows
private theorem box12112_29_gram375_run0_eq : (box12112_29_gram369_right.bind (run row12112Orientation.signs 3 0x867393626132)) = box12112_29_gram375_run0 := by decide +kernel

private theorem box12112_29_gram375_run : box12112_29_gram369_right.bind (run row12112Orientation.signs 3 0x867393626132) = box12112_29_gram375_run0 :=
  box12112_29_gram375_run0_eq

private def box12112_29_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram375_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram375_left : Option (Grid 12) := box12112_29_gram375_leftRows.map Grid.ofRows
private theorem box12112_29_gram375_left_eq : splitChild? row12112Orientation.signs box12112_29_gram375_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram375_left := by decide +kernel

private def box12112_29_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram375_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram375_right : Option (Grid 12) := box12112_29_gram375_rightRows.map Grid.ofRows
private theorem box12112_29_gram375_right_eq : splitChild? row12112Orientation.signs box12112_29_gram375_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram375_right := by decide +kernel

private def box12112_29_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram375_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_29_gram376_run0 : Option (Grid 12) := box12112_29_gram376_run0Rows.map Grid.ofRows
private theorem box12112_29_gram376_run0_eq : (box12112_29_gram375_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_29_gram376_run0 := by decide +kernel

private theorem box12112_29_gram376_run : box12112_29_gram375_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_29_gram376_run0 :=
  box12112_29_gram376_run0_eq

def box12112_29_gram376 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_29_gram376_checked : box12112_29_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram376_run (by decide +kernel)

private def box12112_29_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram375_right.bind (run row12112Orientation.signs 3 0x867376327285))).map Grid.toRows)
private def box12112_29_gram377_run0 : Option (Grid 12) := box12112_29_gram377_run0Rows.map Grid.ofRows
private theorem box12112_29_gram377_run0_eq : (box12112_29_gram375_right.bind (run row12112Orientation.signs 3 0x867376327285)) = box12112_29_gram377_run0 := by decide +kernel

private theorem box12112_29_gram377_run : box12112_29_gram375_right.bind (run row12112Orientation.signs 3 0x867376327285) = box12112_29_gram377_run0 :=
  box12112_29_gram377_run0_eq

private def box12112_29_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram377_run0 0 0 2 3 (71670783531884) false).map Grid.toRows)
private def box12112_29_gram377_left : Option (Grid 12) := box12112_29_gram377_leftRows.map Grid.ofRows
private theorem box12112_29_gram377_left_eq : splitChild? row12112Orientation.signs box12112_29_gram377_run0 0 0 2 3 (71670783531884) false = box12112_29_gram377_left := by decide +kernel

private def box12112_29_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram377_run0 0 0 2 3 (71670783531884) true).map Grid.toRows)
private def box12112_29_gram377_right : Option (Grid 12) := box12112_29_gram377_rightRows.map Grid.ofRows
private theorem box12112_29_gram377_right_eq : splitChild? row12112Orientation.signs box12112_29_gram377_run0 0 0 2 3 (71670783531884) true = box12112_29_gram377_right := by decide +kernel

private def box12112_29_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram377_left.bind (run row12112Orientation.signs 29 0x61946481869064308163806384534031432186904391907142109183718370639362906281528052863276328132613251326032503292712130))).map Grid.toRows)
private def box12112_29_gram378_run0 : Option (Grid 12) := box12112_29_gram378_run0Rows.map Grid.ofRows
private theorem box12112_29_gram378_run0_eq : (box12112_29_gram377_left.bind (run row12112Orientation.signs 29 0x61946481869064308163806384534031432186904391907142109183718370639362906281528052863276328132613251326032503292712130)) = box12112_29_gram378_run0 := by decide +kernel

private theorem box12112_29_gram378_run : box12112_29_gram377_left.bind (run row12112Orientation.signs 29 0x61946481869064308163806384534031432186904391907142109183718370639362906281528052863276328132613251326032503292712130) = box12112_29_gram378_run0 :=
  box12112_29_gram378_run0_eq

def box12112_29_gram378 : Tree 12 := .close 29 0x61946481869064308163806384534031432186904391907142109183718370639362906281528052863276328132613251326032503292712130
private theorem box12112_29_gram378_checked : box12112_29_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram378_run (by decide +kernel)

private def box12112_29_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram377_right.bind (run row12112Orientation.signs 14 0x81969183869293629271928672839183718381528632813261322130))).map Grid.toRows)
private def box12112_29_gram379_run0 : Option (Grid 12) := box12112_29_gram379_run0Rows.map Grid.ofRows
private theorem box12112_29_gram379_run0_eq : (box12112_29_gram377_right.bind (run row12112Orientation.signs 14 0x81969183869293629271928672839183718381528632813261322130)) = box12112_29_gram379_run0 := by decide +kernel

private theorem box12112_29_gram379_run : box12112_29_gram377_right.bind (run row12112Orientation.signs 14 0x81969183869293629271928672839183718381528632813261322130) = box12112_29_gram379_run0 :=
  box12112_29_gram379_run0_eq

def box12112_29_gram379 : Tree 12 := .close 14 0x81969183869293629271928672839183718381528632813261322130
private theorem box12112_29_gram379_checked : box12112_29_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram377_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram379_run (by decide +kernel)

def box12112_29_gram377 : Tree 12 := .split 3 0x867376327285 2 3 (71670783531884) box12112_29_gram378 box12112_29_gram379
private theorem box12112_29_gram377_checked : box12112_29_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram375_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram377_run box12112_29_gram377_left_eq box12112_29_gram377_right_eq box12112_29_gram378_checked box12112_29_gram379_checked

def box12112_29_gram375 : Tree 12 := .split 3 0x867393626132 2 8 (-130578416770590) box12112_29_gram376 box12112_29_gram377
private theorem box12112_29_gram375_checked : box12112_29_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram375_run box12112_29_gram375_left_eq box12112_29_gram375_right_eq box12112_29_gram376_checked box12112_29_gram377_checked

def box12112_29_gram369 : Tree 12 := .split 8 0x92717521728372634253813251322130 3 6 (9634827184666) box12112_29_gram370 box12112_29_gram375
private theorem box12112_29_gram369_checked : box12112_29_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram369_run box12112_29_gram369_left_eq box12112_29_gram369_right_eq box12112_29_gram370_checked box12112_29_gram375_checked

def box12112_29_gram353 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram354 box12112_29_gram369
private theorem box12112_29_gram353_checked : box12112_29_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram353_run box12112_29_gram353_left_eq box12112_29_gram353_right_eq box12112_29_gram354_checked box12112_29_gram369_checked

def box12112_29_gram349 : Tree 12 := .split 7 0x8673516350635162653261326032 2 8 (-141828560338007) box12112_29_gram350 box12112_29_gram353
private theorem box12112_29_gram349_checked : box12112_29_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram349_run box12112_29_gram349_left_eq box12112_29_gram349_right_eq box12112_29_gram350_checked box12112_29_gram353_checked

def box12112_29_gram331 : Tree 12 := .split 2 0x72832130 3 6 (-2111913671677) box12112_29_gram332 box12112_29_gram349
theorem box12112_29_gram331_checked : box12112_29_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram207_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram331_run box12112_29_gram331_left_eq box12112_29_gram331_right_eq box12112_29_gram332_checked box12112_29_gram349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
