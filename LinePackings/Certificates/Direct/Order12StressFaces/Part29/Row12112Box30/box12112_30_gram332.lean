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
private def box12112_30_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132))).map Grid.toRows)
private def box12112_30_gram332_run0 : Option (Grid 12) := box12112_30_gram332_run0Rows.map Grid.ofRows
private theorem box12112_30_gram332_run0_eq : (box12112_30_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132)) = box12112_30_gram332_run0 := by decide +kernel

private theorem box12112_30_gram332_run : box12112_30_gram331_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132) = box12112_30_gram332_run0 :=
  box12112_30_gram332_run0_eq

private def box12112_30_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram332_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram332_left : Option (Grid 12) := box12112_30_gram332_leftRows.map Grid.ofRows
private theorem box12112_30_gram332_left_eq : splitChild? row12112Orientation.signs box12112_30_gram332_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram332_left := by decide +kernel

private def box12112_30_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram332_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram332_right : Option (Grid 12) := box12112_30_gram332_rightRows.map Grid.ofRows
private theorem box12112_30_gram332_right_eq : splitChild? row12112Orientation.signs box12112_30_gram332_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram332_right := by decide +kernel

private def box12112_30_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram332_left.bind (run row12112Orientation.signs 9 0x329882969362927192867283918386328132))).map Grid.toRows)
private def box12112_30_gram333_run0 : Option (Grid 12) := box12112_30_gram333_run0Rows.map Grid.ofRows
private theorem box12112_30_gram333_run0_eq : (box12112_30_gram332_left.bind (run row12112Orientation.signs 9 0x329882969362927192867283918386328132)) = box12112_30_gram333_run0 := by decide +kernel

private theorem box12112_30_gram333_run : box12112_30_gram332_left.bind (run row12112Orientation.signs 9 0x329882969362927192867283918386328132) = box12112_30_gram333_run0 :=
  box12112_30_gram333_run0_eq

def box12112_30_gram333 : Tree 12 := .close 9 0x329882969362927192867283918386328132
private theorem box12112_30_gram333_checked : box12112_30_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram333_run (by decide +kernel)

private theorem box12112_30_gram334_run : box12112_30_gram332_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram332_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram332_right

private def box12112_30_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram332_right 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram334_left : Option (Grid 12) := box12112_30_gram334_leftRows.map Grid.ofRows
private theorem box12112_30_gram334_left_eq : splitChild? row12112Orientation.signs box12112_30_gram332_right 0 0 2 3 (65741698045356) false = box12112_30_gram334_left := by decide +kernel

private def box12112_30_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram332_right 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram334_right : Option (Grid 12) := box12112_30_gram334_rightRows.map Grid.ofRows
private theorem box12112_30_gram334_right_eq : splitChild? row12112Orientation.signs box12112_30_gram332_right 0 0 2 3 (65741698045356) true = box12112_30_gram334_right := by decide +kernel

private def box12112_30_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram334_left.bind (run row12112Orientation.signs 6 0x503250626532513260322130))).map Grid.toRows)
private def box12112_30_gram335_run0 : Option (Grid 12) := box12112_30_gram335_run0Rows.map Grid.ofRows
private theorem box12112_30_gram335_run0_eq : (box12112_30_gram334_left.bind (run row12112Orientation.signs 6 0x503250626532513260322130)) = box12112_30_gram335_run0 := by decide +kernel

private theorem box12112_30_gram335_run : box12112_30_gram334_left.bind (run row12112Orientation.signs 6 0x503250626532513260322130) = box12112_30_gram335_run0 :=
  box12112_30_gram335_run0_eq

private def box12112_30_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram335_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram335_left : Option (Grid 12) := box12112_30_gram335_leftRows.map Grid.ofRows
private theorem box12112_30_gram335_left_eq : splitChild? row12112Orientation.signs box12112_30_gram335_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram335_left := by decide +kernel

private def box12112_30_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram335_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram335_right : Option (Grid 12) := box12112_30_gram335_rightRows.map Grid.ofRows
private theorem box12112_30_gram335_right_eq : splitChild? row12112Orientation.signs box12112_30_gram335_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram335_right := by decide +kernel

private def box12112_30_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram335_left.bind (run row12112Orientation.signs 3 0x867372636132))).map Grid.toRows)
private def box12112_30_gram336_run0 : Option (Grid 12) := box12112_30_gram336_run0Rows.map Grid.ofRows
private theorem box12112_30_gram336_run0_eq : (box12112_30_gram335_left.bind (run row12112Orientation.signs 3 0x867372636132)) = box12112_30_gram336_run0 := by decide +kernel

private theorem box12112_30_gram336_run : box12112_30_gram335_left.bind (run row12112Orientation.signs 3 0x867372636132) = box12112_30_gram336_run0 :=
  box12112_30_gram336_run0_eq

private def box12112_30_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram336_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram336_left : Option (Grid 12) := box12112_30_gram336_leftRows.map Grid.ofRows
private theorem box12112_30_gram336_left_eq : splitChild? row12112Orientation.signs box12112_30_gram336_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram336_left := by decide +kernel

private def box12112_30_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram336_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram336_right : Option (Grid 12) := box12112_30_gram336_rightRows.map Grid.ofRows
private theorem box12112_30_gram336_right_eq : splitChild? row12112Orientation.signs box12112_30_gram336_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram336_right := by decide +kernel

private def box12112_30_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram336_left.bind (run row12112Orientation.signs 13 0x6198819681638692917292719286728391837183815286328132))).map Grid.toRows)
private def box12112_30_gram337_run0 : Option (Grid 12) := box12112_30_gram337_run0Rows.map Grid.ofRows
private theorem box12112_30_gram337_run0_eq : (box12112_30_gram336_left.bind (run row12112Orientation.signs 13 0x6198819681638692917292719286728391837183815286328132)) = box12112_30_gram337_run0 := by decide +kernel

private theorem box12112_30_gram337_run : box12112_30_gram336_left.bind (run row12112Orientation.signs 13 0x6198819681638692917292719286728391837183815286328132) = box12112_30_gram337_run0 :=
  box12112_30_gram337_run0_eq

def box12112_30_gram337 : Tree 12 := .close 13 0x6198819681638692917292719286728391837183815286328132
private theorem box12112_30_gram337_checked : box12112_30_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram337_run (by decide +kernel)

private def box12112_30_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram336_right.bind (run row12112Orientation.signs 5 0x86738173763271327283))).map Grid.toRows)
private def box12112_30_gram338_run0 : Option (Grid 12) := box12112_30_gram338_run0Rows.map Grid.ofRows
private theorem box12112_30_gram338_run0_eq : (box12112_30_gram336_right.bind (run row12112Orientation.signs 5 0x86738173763271327283)) = box12112_30_gram338_run0 := by decide +kernel

private theorem box12112_30_gram338_run : box12112_30_gram336_right.bind (run row12112Orientation.signs 5 0x86738173763271327283) = box12112_30_gram338_run0 :=
  box12112_30_gram338_run0_eq

private def box12112_30_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram338_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram338_left : Option (Grid 12) := box12112_30_gram338_leftRows.map Grid.ofRows
private theorem box12112_30_gram338_left_eq : splitChild? row12112Orientation.signs box12112_30_gram338_run0 0 0 2 3 (59764143696730) false = box12112_30_gram338_left := by decide +kernel

private def box12112_30_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram338_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram338_right : Option (Grid 12) := box12112_30_gram338_rightRows.map Grid.ofRows
private theorem box12112_30_gram338_right_eq : splitChild? row12112Orientation.signs box12112_30_gram338_run0 0 0 2 3 (59764143696730) true = box12112_30_gram338_right := by decide +kernel

private def box12112_30_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram338_left.bind (run row12112Orientation.signs 12 0x619464816480849191869183806393628632813261322130))).map Grid.toRows)
private def box12112_30_gram339_run0 : Option (Grid 12) := box12112_30_gram339_run0Rows.map Grid.ofRows
private theorem box12112_30_gram339_run0_eq : (box12112_30_gram338_left.bind (run row12112Orientation.signs 12 0x619464816480849191869183806393628632813261322130)) = box12112_30_gram339_run0 := by decide +kernel

private theorem box12112_30_gram339_run : box12112_30_gram338_left.bind (run row12112Orientation.signs 12 0x619464816480849191869183806393628632813261322130) = box12112_30_gram339_run0 :=
  box12112_30_gram339_run0_eq

def box12112_30_gram339 : Tree 12 := .close 12 0x619464816480849191869183806393628632813261322130
private theorem box12112_30_gram339_checked : box12112_30_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram339_run (by decide +kernel)

private def box12112_30_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram338_right.bind (run row12112Orientation.signs 17 0x21988296819692868163869292719286728391839362863281327132613292712130))).map Grid.toRows)
private def box12112_30_gram340_run0 : Option (Grid 12) := box12112_30_gram340_run0Rows.map Grid.ofRows
private theorem box12112_30_gram340_run0_eq : (box12112_30_gram338_right.bind (run row12112Orientation.signs 17 0x21988296819692868163869292719286728391839362863281327132613292712130)) = box12112_30_gram340_run0 := by decide +kernel

private theorem box12112_30_gram340_run : box12112_30_gram338_right.bind (run row12112Orientation.signs 17 0x21988296819692868163869292719286728391839362863281327132613292712130) = box12112_30_gram340_run0 :=
  box12112_30_gram340_run0_eq

def box12112_30_gram340 : Tree 12 := .close 17 0x21988296819692868163869292719286728391839362863281327132613292712130
private theorem box12112_30_gram340_checked : box12112_30_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram340_run (by decide +kernel)

def box12112_30_gram338 : Tree 12 := .split 5 0x86738173763271327283 2 3 (59764143696730) box12112_30_gram339 box12112_30_gram340
private theorem box12112_30_gram338_checked : box12112_30_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram338_run box12112_30_gram338_left_eq box12112_30_gram338_right_eq box12112_30_gram339_checked box12112_30_gram340_checked

def box12112_30_gram336 : Tree 12 := .split 3 0x867372636132 2 8 (-130922616308686) box12112_30_gram337 box12112_30_gram338
private theorem box12112_30_gram336_checked : box12112_30_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram336_run box12112_30_gram336_left_eq box12112_30_gram336_right_eq box12112_30_gram337_checked box12112_30_gram338_checked

private def box12112_30_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram335_right.bind (run row12112Orientation.signs 4 0x8673653261326032))).map Grid.toRows)
private def box12112_30_gram341_run0 : Option (Grid 12) := box12112_30_gram341_run0Rows.map Grid.ofRows
private theorem box12112_30_gram341_run0_eq : (box12112_30_gram335_right.bind (run row12112Orientation.signs 4 0x8673653261326032)) = box12112_30_gram341_run0 := by decide +kernel

private theorem box12112_30_gram341_run : box12112_30_gram335_right.bind (run row12112Orientation.signs 4 0x8673653261326032) = box12112_30_gram341_run0 :=
  box12112_30_gram341_run0_eq

private def box12112_30_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram341_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram341_left : Option (Grid 12) := box12112_30_gram341_leftRows.map Grid.ofRows
private theorem box12112_30_gram341_left_eq : splitChild? row12112Orientation.signs box12112_30_gram341_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram341_left := by decide +kernel

private def box12112_30_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram341_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram341_right : Option (Grid 12) := box12112_30_gram341_rightRows.map Grid.ofRows
private theorem box12112_30_gram341_right_eq : splitChild? row12112Orientation.signs box12112_30_gram341_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram341_right := by decide +kernel

private def box12112_30_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram341_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086816380638491403186909086907186909065918395829362713243919271907172859065918370639362927175219286768372839183718350828152805286328132))).map Grid.toRows)
private def box12112_30_gram342_run0 : Option (Grid 12) := box12112_30_gram342_run0Rows.map Grid.ofRows
private theorem box12112_30_gram342_run0_eq : (box12112_30_gram341_left.bind (run row12112Orientation.signs 32 0x864186908490619881969086816380638491403186909086907186909065918395829362713243919271907172859065918370639362927175219286768372839183718350828152805286328132)) = box12112_30_gram342_run0 := by decide +kernel

private def box12112_30_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram342_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690868163))).map Grid.toRows)
private def box12112_30_gram342_run32 : Option (Grid 12) := box12112_30_gram342_run32Rows.map Grid.ofRows
private theorem box12112_30_gram342_run32_eq : (box12112_30_gram342_run0.bind (run row12112Orientation.signs 7 0x8641869084906198819690868163)) = box12112_30_gram342_run32 := by decide +kernel

private theorem box12112_30_gram342_run : box12112_30_gram341_left.bind (run row12112Orientation.signs 39 0x864186908490619881969086816380638491403186909086907186909065918395829362713243919271907172859065918370639362927175219286768372839183718350828152805286328132) = box12112_30_gram342_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x864186908490619881969086816380638491403186909086907186909065918395829362713243919271907172859065918370639362927175219286768372839183718350828152805286328132 box12112_30_gram342_run0_eq (box12112_30_gram342_run32_eq)

def box12112_30_gram342 : Tree 12 := .close 39 0x864186908490619881969086816380638491403186909086907186909065918395829362713243919271907172859065918370639362927175219286768372839183718350828152805286328132
private theorem box12112_30_gram342_checked : box12112_30_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram342_run (by decide +kernel)

private def box12112_30_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram341_right.bind (run row12112Orientation.signs 2 0x53828652))).map Grid.toRows)
private def box12112_30_gram343_run0 : Option (Grid 12) := box12112_30_gram343_run0Rows.map Grid.ofRows
private theorem box12112_30_gram343_run0_eq : (box12112_30_gram341_right.bind (run row12112Orientation.signs 2 0x53828652)) = box12112_30_gram343_run0 := by decide +kernel

private theorem box12112_30_gram343_run : box12112_30_gram341_right.bind (run row12112Orientation.signs 2 0x53828652) = box12112_30_gram343_run0 :=
  box12112_30_gram343_run0_eq

private def box12112_30_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram343_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram343_left : Option (Grid 12) := box12112_30_gram343_leftRows.map Grid.ofRows
private theorem box12112_30_gram343_left_eq : splitChild? row12112Orientation.signs box12112_30_gram343_run0 0 0 2 3 (59764143696730) false = box12112_30_gram343_left := by decide +kernel

private def box12112_30_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram343_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram343_right : Option (Grid 12) := box12112_30_gram343_rightRows.map Grid.ofRows
private theorem box12112_30_gram343_right_eq : splitChild? row12112Orientation.signs box12112_30_gram343_run0 0 0 2 3 (59764143696730) true = box12112_30_gram343_right := by decide +kernel

private def box12112_30_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram343_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a194b563b2639182b37265328132713251329286b276b165768372835382815286322130))).map Grid.toRows)
private def box12112_30_gram344_run0 : Option (Grid 12) := box12112_30_gram344_run0Rows.map Grid.ofRows
private theorem box12112_30_gram344_run0_eq : (box12112_30_gram343_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a194b563b2639182b37265328132713251329286b276b165768372835382815286322130)) = box12112_30_gram344_run0 := by decide +kernel

private theorem box12112_30_gram344_run : box12112_30_gram343_left.bind (run row12112Orientation.signs 20 0x21b7b1a5a194b563b2639182b37265328132713251329286b276b165768372835382815286322130) = box12112_30_gram344_run0 :=
  box12112_30_gram344_run0_eq

def box12112_30_gram344 : Tree 12 := .close 20 0x21b7b1a5a194b563b2639182b37265328132713251329286b276b165768372835382815286322130
private theorem box12112_30_gram344_checked : box12112_30_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram343_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram344_run (by decide +kernel)

private def box12112_30_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram343_right.bind (run row12112Orientation.signs 32 0x61848491648186908196809690869183936290628632849192719071928691838673817393629062763271327032927192867283918372638652863265328132613260322130))).map Grid.toRows)
private def box12112_30_gram345_run0 : Option (Grid 12) := box12112_30_gram345_run0Rows.map Grid.ofRows
private theorem box12112_30_gram345_run0_eq : (box12112_30_gram343_right.bind (run row12112Orientation.signs 32 0x61848491648186908196809690869183936290628632849192719071928691838673817393629062763271327032927192867283918372638652863265328132613260322130)) = box12112_30_gram345_run0 := by decide +kernel

private def box12112_30_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram345_run0.bind (run row12112Orientation.signs 3 0x618484916481))).map Grid.toRows)
private def box12112_30_gram345_run32 : Option (Grid 12) := box12112_30_gram345_run32Rows.map Grid.ofRows
private theorem box12112_30_gram345_run32_eq : (box12112_30_gram345_run0.bind (run row12112Orientation.signs 3 0x618484916481)) = box12112_30_gram345_run32 := by decide +kernel

private theorem box12112_30_gram345_run : box12112_30_gram343_right.bind (run row12112Orientation.signs 35 0x61848491648186908196809690869183936290628632849192719071928691838673817393629062763271327032927192867283918372638652863265328132613260322130) = box12112_30_gram345_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x61848491648186908196809690869183936290628632849192719071928691838673817393629062763271327032927192867283918372638652863265328132613260322130 box12112_30_gram345_run0_eq (box12112_30_gram345_run32_eq)

def box12112_30_gram345 : Tree 12 := .close 35 0x61848491648186908196809690869183936290628632849192719071928691838673817393629062763271327032927192867283918372638652863265328132613260322130
private theorem box12112_30_gram345_checked : box12112_30_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram343_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram345_run (by decide +kernel)

def box12112_30_gram343 : Tree 12 := .split 2 0x53828652 2 3 (59764143696730) box12112_30_gram344 box12112_30_gram345
private theorem box12112_30_gram343_checked : box12112_30_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram341_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram343_run box12112_30_gram343_left_eq box12112_30_gram343_right_eq box12112_30_gram344_checked box12112_30_gram345_checked

def box12112_30_gram341 : Tree 12 := .split 4 0x8673653261326032 2 8 (-130922616308686) box12112_30_gram342 box12112_30_gram343
private theorem box12112_30_gram341_checked : box12112_30_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram341_run box12112_30_gram341_left_eq box12112_30_gram341_right_eq box12112_30_gram342_checked box12112_30_gram343_checked

def box12112_30_gram335 : Tree 12 := .split 6 0x503250626532513260322130 3 6 (-13386241291612) box12112_30_gram336 box12112_30_gram341
private theorem box12112_30_gram335_checked : box12112_30_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram335_run box12112_30_gram335_left_eq box12112_30_gram335_right_eq box12112_30_gram336_checked box12112_30_gram341_checked

private def box12112_30_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram334_right.bind (run row12112Orientation.signs 14 0x70329271918393629271928672837183726381528632813251322130))).map Grid.toRows)
private def box12112_30_gram346_run0 : Option (Grid 12) := box12112_30_gram346_run0Rows.map Grid.ofRows
private theorem box12112_30_gram346_run0_eq : (box12112_30_gram334_right.bind (run row12112Orientation.signs 14 0x70329271918393629271928672837183726381528632813251322130)) = box12112_30_gram346_run0 := by decide +kernel

private theorem box12112_30_gram346_run : box12112_30_gram334_right.bind (run row12112Orientation.signs 14 0x70329271918393629271928672837183726381528632813251322130) = box12112_30_gram346_run0 :=
  box12112_30_gram346_run0_eq

private def box12112_30_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram346_run0 0 0 3 6 (-13386241291612) false).map Grid.toRows)
private def box12112_30_gram346_left : Option (Grid 12) := box12112_30_gram346_leftRows.map Grid.ofRows
private theorem box12112_30_gram346_left_eq : splitChild? row12112Orientation.signs box12112_30_gram346_run0 0 0 3 6 (-13386241291612) false = box12112_30_gram346_left := by decide +kernel

private def box12112_30_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram346_run0 0 0 3 6 (-13386241291612) true).map Grid.toRows)
private def box12112_30_gram346_right : Option (Grid 12) := box12112_30_gram346_rightRows.map Grid.ofRows
private theorem box12112_30_gram346_right_eq : splitChild? row12112Orientation.signs box12112_30_gram346_run0 0 0 3 6 (-13386241291612) true = box12112_30_gram346_right := by decide +kernel

private def box12112_30_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram346_left.bind (run row12112Orientation.signs 3 0x803282968632))).map Grid.toRows)
private def box12112_30_gram347_run0 : Option (Grid 12) := box12112_30_gram347_run0Rows.map Grid.ofRows
private theorem box12112_30_gram347_run0_eq : (box12112_30_gram346_left.bind (run row12112Orientation.signs 3 0x803282968632)) = box12112_30_gram347_run0 := by decide +kernel

private theorem box12112_30_gram347_run : box12112_30_gram346_left.bind (run row12112Orientation.signs 3 0x803282968632) = box12112_30_gram347_run0 :=
  box12112_30_gram347_run0_eq

def box12112_30_gram347 : Tree 12 := .close 3 0x803282968632
private theorem box12112_30_gram347_checked : box12112_30_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram347_run (by decide +kernel)

private def box12112_30_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram346_right.bind (run row12112Orientation.signs 19 0x8096908686329071869082969183718370639062863281329071903182969286768386736032))).map Grid.toRows)
private def box12112_30_gram348_run0 : Option (Grid 12) := box12112_30_gram348_run0Rows.map Grid.ofRows
private theorem box12112_30_gram348_run0_eq : (box12112_30_gram346_right.bind (run row12112Orientation.signs 19 0x8096908686329071869082969183718370639062863281329071903182969286768386736032)) = box12112_30_gram348_run0 := by decide +kernel

private theorem box12112_30_gram348_run : box12112_30_gram346_right.bind (run row12112Orientation.signs 19 0x8096908686329071869082969183718370639062863281329071903182969286768386736032) = box12112_30_gram348_run0 :=
  box12112_30_gram348_run0_eq

def box12112_30_gram348 : Tree 12 := .close 19 0x8096908686329071869082969183718370639062863281329071903182969286768386736032
private theorem box12112_30_gram348_checked : box12112_30_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram348_run (by decide +kernel)

def box12112_30_gram346 : Tree 12 := .split 14 0x70329271918393629271928672837183726381528632813251322130 3 6 (-13386241291612) box12112_30_gram347 box12112_30_gram348
private theorem box12112_30_gram346_checked : box12112_30_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram346_run box12112_30_gram346_left_eq box12112_30_gram346_right_eq box12112_30_gram347_checked box12112_30_gram348_checked

def box12112_30_gram334 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram335 box12112_30_gram346
private theorem box12112_30_gram334_checked : box12112_30_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram334_run box12112_30_gram334_left_eq box12112_30_gram334_right_eq box12112_30_gram335_checked box12112_30_gram346_checked

def box12112_30_gram332 : Tree 12 := .split 7 0x9362927186737263516265326132 2 8 (-142149976792584) box12112_30_gram333 box12112_30_gram334
theorem box12112_30_gram332_checked : box12112_30_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram332_run box12112_30_gram332_left_eq box12112_30_gram332_right_eq box12112_30_gram333_checked box12112_30_gram334_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
