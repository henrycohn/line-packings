module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram197_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_31_gram367_run0 : Option (Grid 12) := box12112_31_gram367_run0Rows.map Grid.ofRows
private theorem box12112_31_gram367_run0_eq : (box12112_31_gram197_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_31_gram367_run0 := by decide +kernel

private theorem box12112_31_gram367_run : box12112_31_gram197_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_31_gram367_run0 :=
  box12112_31_gram367_run0_eq

private def box12112_31_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram367_run0 0 0 3 6 (-1196154629920) false).map Grid.toRows)
private def box12112_31_gram367_left : Option (Grid 12) := box12112_31_gram367_leftRows.map Grid.ofRows
private theorem box12112_31_gram367_left_eq : splitChild? row12112Orientation.signs box12112_31_gram367_run0 0 0 3 6 (-1196154629920) false = box12112_31_gram367_left := by decide +kernel

private def box12112_31_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram367_run0 0 0 3 6 (-1196154629920) true).map Grid.toRows)
private def box12112_31_gram367_right : Option (Grid 12) := box12112_31_gram367_rightRows.map Grid.ofRows
private theorem box12112_31_gram367_right_eq : splitChild? row12112Orientation.signs box12112_31_gram367_run0 0 0 3 6 (-1196154629920) true = box12112_31_gram367_right := by decide +kernel

private def box12112_31_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram367_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132))).map Grid.toRows)
private def box12112_31_gram368_run0 : Option (Grid 12) := box12112_31_gram368_run0Rows.map Grid.ofRows
private theorem box12112_31_gram368_run0_eq : (box12112_31_gram367_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132)) = box12112_31_gram368_run0 := by decide +kernel

private theorem box12112_31_gram368_run : box12112_31_gram367_left.bind (run row12112Orientation.signs 7 0x9362927186737263516265326132) = box12112_31_gram368_run0 :=
  box12112_31_gram368_run0_eq

private def box12112_31_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram368_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram368_left : Option (Grid 12) := box12112_31_gram368_leftRows.map Grid.ofRows
private theorem box12112_31_gram368_left_eq : splitChild? row12112Orientation.signs box12112_31_gram368_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram368_left := by decide +kernel

private def box12112_31_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram368_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram368_right : Option (Grid 12) := box12112_31_gram368_rightRows.map Grid.ofRows
private theorem box12112_31_gram368_right_eq : splitChild? row12112Orientation.signs box12112_31_gram368_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram368_right := by decide +kernel

private def box12112_31_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram368_left.bind (run row12112Orientation.signs 14 0x81968193918386929362927121303298928672839183718386328132))).map Grid.toRows)
private def box12112_31_gram369_run0 : Option (Grid 12) := box12112_31_gram369_run0Rows.map Grid.ofRows
private theorem box12112_31_gram369_run0_eq : (box12112_31_gram368_left.bind (run row12112Orientation.signs 14 0x81968193918386929362927121303298928672839183718386328132)) = box12112_31_gram369_run0 := by decide +kernel

private theorem box12112_31_gram369_run : box12112_31_gram368_left.bind (run row12112Orientation.signs 14 0x81968193918386929362927121303298928672839183718386328132) = box12112_31_gram369_run0 :=
  box12112_31_gram369_run0_eq

def box12112_31_gram369 : Tree 12 := .close 14 0x81968193918386929362927121303298928672839183718386328132
private theorem box12112_31_gram369_checked : box12112_31_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram369_run (by decide +kernel)

private theorem box12112_31_gram370_run : box12112_31_gram368_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram368_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram368_right

private def box12112_31_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram368_right 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram370_left : Option (Grid 12) := box12112_31_gram370_leftRows.map Grid.ofRows
private theorem box12112_31_gram370_left_eq : splitChild? row12112Orientation.signs box12112_31_gram368_right 0 0 2 3 (65859129172348) false = box12112_31_gram370_left := by decide +kernel

private def box12112_31_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram368_right 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram370_right : Option (Grid 12) := box12112_31_gram370_rightRows.map Grid.ofRows
private theorem box12112_31_gram370_right_eq : splitChild? row12112Orientation.signs box12112_31_gram368_right 0 0 2 3 (65859129172348) true = box12112_31_gram370_right := by decide +kernel

private def box12112_31_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram370_left.bind (run row12112Orientation.signs 7 0x5032506286326532513260322130))).map Grid.toRows)
private def box12112_31_gram371_run0 : Option (Grid 12) := box12112_31_gram371_run0Rows.map Grid.ofRows
private theorem box12112_31_gram371_run0_eq : (box12112_31_gram370_left.bind (run row12112Orientation.signs 7 0x5032506286326532513260322130)) = box12112_31_gram371_run0 := by decide +kernel

private theorem box12112_31_gram371_run : box12112_31_gram370_left.bind (run row12112Orientation.signs 7 0x5032506286326532513260322130) = box12112_31_gram371_run0 :=
  box12112_31_gram371_run0_eq

private def box12112_31_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram371_run0 0 0 3 6 (-12912544200996) false).map Grid.toRows)
private def box12112_31_gram371_left : Option (Grid 12) := box12112_31_gram371_leftRows.map Grid.ofRows
private theorem box12112_31_gram371_left_eq : splitChild? row12112Orientation.signs box12112_31_gram371_run0 0 0 3 6 (-12912544200996) false = box12112_31_gram371_left := by decide +kernel

private def box12112_31_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram371_run0 0 0 3 6 (-12912544200996) true).map Grid.toRows)
private def box12112_31_gram371_right : Option (Grid 12) := box12112_31_gram371_rightRows.map Grid.ofRows
private theorem box12112_31_gram371_right_eq : splitChild? row12112Orientation.signs box12112_31_gram371_run0 0 0 3 6 (-12912544200996) true = box12112_31_gram371_right := by decide +kernel

private def box12112_31_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram371_left.bind (run row12112Orientation.signs 2 0x86736132))).map Grid.toRows)
private def box12112_31_gram372_run0 : Option (Grid 12) := box12112_31_gram372_run0Rows.map Grid.ofRows
private theorem box12112_31_gram372_run0_eq : (box12112_31_gram371_left.bind (run row12112Orientation.signs 2 0x86736132)) = box12112_31_gram372_run0 := by decide +kernel

private theorem box12112_31_gram372_run : box12112_31_gram371_left.bind (run row12112Orientation.signs 2 0x86736132) = box12112_31_gram372_run0 :=
  box12112_31_gram372_run0_eq

private def box12112_31_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram372_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram372_left : Option (Grid 12) := box12112_31_gram372_leftRows.map Grid.ofRows
private theorem box12112_31_gram372_left_eq : splitChild? row12112Orientation.signs box12112_31_gram372_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram372_left := by decide +kernel

private def box12112_31_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram372_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram372_right : Option (Grid 12) := box12112_31_gram372_rightRows.map Grid.ofRows
private theorem box12112_31_gram372_right_eq : splitChild? row12112Orientation.signs box12112_31_gram372_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram372_right := by decide +kernel

private def box12112_31_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram372_left.bind (run row12112Orientation.signs 12 0x619881968163869291727132927192867283918386328132))).map Grid.toRows)
private def box12112_31_gram373_run0 : Option (Grid 12) := box12112_31_gram373_run0Rows.map Grid.ofRows
private theorem box12112_31_gram373_run0_eq : (box12112_31_gram372_left.bind (run row12112Orientation.signs 12 0x619881968163869291727132927192867283918386328132)) = box12112_31_gram373_run0 := by decide +kernel

private theorem box12112_31_gram373_run : box12112_31_gram372_left.bind (run row12112Orientation.signs 12 0x619881968163869291727132927192867283918386328132) = box12112_31_gram373_run0 :=
  box12112_31_gram373_run0_eq

def box12112_31_gram373 : Tree 12 := .close 12 0x619881968163869291727132927192867283918386328132
private theorem box12112_31_gram373_checked : box12112_31_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram372_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram373_run (by decide +kernel)

private theorem box12112_31_gram374_run : box12112_31_gram372_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram372_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram372_right

private def box12112_31_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram372_right 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram374_left : Option (Grid 12) := box12112_31_gram374_leftRows.map Grid.ofRows
private theorem box12112_31_gram374_left_eq : splitChild? row12112Orientation.signs box12112_31_gram372_right 0 0 2 3 (59953624998288) false = box12112_31_gram374_left := by decide +kernel

private def box12112_31_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram372_right 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram374_right : Option (Grid 12) := box12112_31_gram374_rightRows.map Grid.ofRows
private theorem box12112_31_gram374_right_eq : splitChild? row12112Orientation.signs box12112_31_gram372_right 0 0 2 3 (59953624998288) true = box12112_31_gram374_right := by decide +kernel

private def box12112_31_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram374_left.bind (run row12112Orientation.signs 17 0x61946481648084919186918380639362863281328652815265326132513260322130))).map Grid.toRows)
private def box12112_31_gram375_run0 : Option (Grid 12) := box12112_31_gram375_run0Rows.map Grid.ofRows
private theorem box12112_31_gram375_run0_eq : (box12112_31_gram374_left.bind (run row12112Orientation.signs 17 0x61946481648084919186918380639362863281328652815265326132513260322130)) = box12112_31_gram375_run0 := by decide +kernel

private theorem box12112_31_gram375_run : box12112_31_gram374_left.bind (run row12112Orientation.signs 17 0x61946481648084919186918380639362863281328652815265326132513260322130) = box12112_31_gram375_run0 :=
  box12112_31_gram375_run0_eq

def box12112_31_gram375 : Tree 12 := .close 17 0x61946481648084919186918380639362863281328652815265326132513260322130
private theorem box12112_31_gram375_checked : box12112_31_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram374_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram375_run (by decide +kernel)

private def box12112_31_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram374_right.bind (run row12112Orientation.signs 19 0x8491846186216198819691838163869293629271928672839183726393628632813261322130))).map Grid.toRows)
private def box12112_31_gram376_run0 : Option (Grid 12) := box12112_31_gram376_run0Rows.map Grid.ofRows
private theorem box12112_31_gram376_run0_eq : (box12112_31_gram374_right.bind (run row12112Orientation.signs 19 0x8491846186216198819691838163869293629271928672839183726393628632813261322130)) = box12112_31_gram376_run0 := by decide +kernel

private theorem box12112_31_gram376_run : box12112_31_gram374_right.bind (run row12112Orientation.signs 19 0x8491846186216198819691838163869293629271928672839183726393628632813261322130) = box12112_31_gram376_run0 :=
  box12112_31_gram376_run0_eq

def box12112_31_gram376 : Tree 12 := .close 19 0x8491846186216198819691838163869293629271928672839183726393628632813261322130
private theorem box12112_31_gram376_checked : box12112_31_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram374_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram376_run (by decide +kernel)

def box12112_31_gram374 : Tree 12 := .split 0 0x0 2 3 (59953624998288) box12112_31_gram375 box12112_31_gram376
private theorem box12112_31_gram374_checked : box12112_31_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram372_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram374_run box12112_31_gram374_left_eq box12112_31_gram374_right_eq box12112_31_gram375_checked box12112_31_gram376_checked

def box12112_31_gram372 : Tree 12 := .split 2 0x86736132 2 8 (-131267027983806) box12112_31_gram373 box12112_31_gram374
private theorem box12112_31_gram372_checked : box12112_31_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram371_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram372_run box12112_31_gram372_left_eq box12112_31_gram372_right_eq box12112_31_gram373_checked box12112_31_gram374_checked

private def box12112_31_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram371_right.bind (run row12112Orientation.signs 4 0x7683867361326032))).map Grid.toRows)
private def box12112_31_gram377_run0 : Option (Grid 12) := box12112_31_gram377_run0Rows.map Grid.ofRows
private theorem box12112_31_gram377_run0_eq : (box12112_31_gram371_right.bind (run row12112Orientation.signs 4 0x7683867361326032)) = box12112_31_gram377_run0 := by decide +kernel

private theorem box12112_31_gram377_run : box12112_31_gram371_right.bind (run row12112Orientation.signs 4 0x7683867361326032) = box12112_31_gram377_run0 :=
  box12112_31_gram377_run0_eq

private def box12112_31_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram377_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram377_left : Option (Grid 12) := box12112_31_gram377_leftRows.map Grid.ofRows
private theorem box12112_31_gram377_left_eq : splitChild? row12112Orientation.signs box12112_31_gram377_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram377_left := by decide +kernel

private def box12112_31_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram377_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram377_right : Option (Grid 12) := box12112_31_gram377_rightRows.map Grid.ofRows
private theorem box12112_31_gram377_right_eq : splitChild? row12112Orientation.signs box12112_31_gram377_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram377_right := by decide +kernel

private def box12112_31_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram377_left.bind (run row12112Orientation.signs 32 0x61946481869061988196908691838163936284919271869090659582956271329271907172859065918370639362927175219286768372839183718350828152805286328132))).map Grid.toRows)
private def box12112_31_gram378_run0 : Option (Grid 12) := box12112_31_gram378_run0Rows.map Grid.ofRows
private theorem box12112_31_gram378_run0_eq : (box12112_31_gram377_left.bind (run row12112Orientation.signs 32 0x61946481869061988196908691838163936284919271869090659582956271329271907172859065918370639362927175219286768372839183718350828152805286328132)) = box12112_31_gram378_run0 := by decide +kernel

private def box12112_31_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram378_run0.bind (run row12112Orientation.signs 3 0x619464818690))).map Grid.toRows)
private def box12112_31_gram378_run32 : Option (Grid 12) := box12112_31_gram378_run32Rows.map Grid.ofRows
private theorem box12112_31_gram378_run32_eq : (box12112_31_gram378_run0.bind (run row12112Orientation.signs 3 0x619464818690)) = box12112_31_gram378_run32 := by decide +kernel

private theorem box12112_31_gram378_run : box12112_31_gram377_left.bind (run row12112Orientation.signs 35 0x61946481869061988196908691838163936284919271869090659582956271329271907172859065918370639362927175219286768372839183718350828152805286328132) = box12112_31_gram378_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x61946481869061988196908691838163936284919271869090659582956271329271907172859065918370639362927175219286768372839183718350828152805286328132 box12112_31_gram378_run0_eq (box12112_31_gram378_run32_eq)

def box12112_31_gram378 : Tree 12 := .close 35 0x61946481869061988196908691838163936284919271869090659582956271329271907172859065918370639362927175219286768372839183718350828152805286328132
private theorem box12112_31_gram378_checked : box12112_31_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram377_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram378_run (by decide +kernel)

private theorem box12112_31_gram379_run : box12112_31_gram377_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram377_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram377_right

private def box12112_31_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram377_right 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram379_left : Option (Grid 12) := box12112_31_gram379_leftRows.map Grid.ofRows
private theorem box12112_31_gram379_left_eq : splitChild? row12112Orientation.signs box12112_31_gram377_right 0 0 2 3 (59953624998288) false = box12112_31_gram379_left := by decide +kernel

private def box12112_31_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram377_right 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram379_right : Option (Grid 12) := box12112_31_gram379_rightRows.map Grid.ofRows
private theorem box12112_31_gram379_right_eq : splitChild? row12112Orientation.signs box12112_31_gram377_right 0 0 2 3 (59953624998288) true = box12112_31_gram379_right := by decide +kernel

private def box12112_31_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram379_left.bind (run row12112Orientation.signs 21 0x61b7b1a5a194b563b372b17291729286b27686327632653271325132b165728353828652653261322130))).map Grid.toRows)
private def box12112_31_gram380_run0 : Option (Grid 12) := box12112_31_gram380_run0Rows.map Grid.ofRows
private theorem box12112_31_gram380_run0_eq : (box12112_31_gram379_left.bind (run row12112Orientation.signs 21 0x61b7b1a5a194b563b372b17291729286b27686327632653271325132b165728353828652653261322130)) = box12112_31_gram380_run0 := by decide +kernel

private theorem box12112_31_gram380_run : box12112_31_gram379_left.bind (run row12112Orientation.signs 21 0x61b7b1a5a194b563b372b17291729286b27686327632653271325132b165728353828652653261322130) = box12112_31_gram380_run0 :=
  box12112_31_gram380_run0_eq

def box12112_31_gram380 : Tree 12 := .close 21 0x61b7b1a5a194b563b372b17291729286b27686327632653271325132b165728353828652653261322130
private theorem box12112_31_gram380_checked : box12112_31_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram379_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram380_run (by decide +kernel)

private def box12112_31_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram379_right.bind (run row12112Orientation.signs 32 0x86418690619881968491907186909086918381638063936290628632927190718690928672859183718370639362906286528152805276326532513250329271907175219286728391837183706353829362906286528152863265328132613260322130))).map Grid.toRows)
private def box12112_31_gram381_run0 : Option (Grid 12) := box12112_31_gram381_run0Rows.map Grid.ofRows
private theorem box12112_31_gram381_run0_eq : (box12112_31_gram379_right.bind (run row12112Orientation.signs 32 0x86418690619881968491907186909086918381638063936290628632927190718690928672859183718370639362906286528152805276326532513250329271907175219286728391837183706353829362906286528152863265328132613260322130)) = box12112_31_gram381_run0 := by decide +kernel

private def box12112_31_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram381_run0.bind (run row12112Orientation.signs 18 0x864186906198819684919071869090869183816380639362906286329271907186909286))).map Grid.toRows)
private def box12112_31_gram381_run32 : Option (Grid 12) := box12112_31_gram381_run32Rows.map Grid.ofRows
private theorem box12112_31_gram381_run32_eq : (box12112_31_gram381_run0.bind (run row12112Orientation.signs 18 0x864186906198819684919071869090869183816380639362906286329271907186909286)) = box12112_31_gram381_run32 := by decide +kernel

private theorem box12112_31_gram381_run : box12112_31_gram379_right.bind (run row12112Orientation.signs 50 0x86418690619881968491907186909086918381638063936290628632927190718690928672859183718370639362906286528152805276326532513250329271907175219286728391837183706353829362906286528152863265328132613260322130) = box12112_31_gram381_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x86418690619881968491907186909086918381638063936290628632927190718690928672859183718370639362906286528152805276326532513250329271907175219286728391837183706353829362906286528152863265328132613260322130 box12112_31_gram381_run0_eq (box12112_31_gram381_run32_eq)

def box12112_31_gram381 : Tree 12 := .close 50 0x86418690619881968491907186909086918381638063936290628632927190718690928672859183718370639362906286528152805276326532513250329271907175219286728391837183706353829362906286528152863265328132613260322130
private theorem box12112_31_gram381_checked : box12112_31_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram379_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram381_run (by decide +kernel)

def box12112_31_gram379 : Tree 12 := .split 0 0x0 2 3 (59953624998288) box12112_31_gram380 box12112_31_gram381
private theorem box12112_31_gram379_checked : box12112_31_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram377_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram379_run box12112_31_gram379_left_eq box12112_31_gram379_right_eq box12112_31_gram380_checked box12112_31_gram381_checked

def box12112_31_gram377 : Tree 12 := .split 4 0x7683867361326032 2 8 (-131267027983806) box12112_31_gram378 box12112_31_gram379
private theorem box12112_31_gram377_checked : box12112_31_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram377_run box12112_31_gram377_left_eq box12112_31_gram377_right_eq box12112_31_gram378_checked box12112_31_gram379_checked

def box12112_31_gram371 : Tree 12 := .split 7 0x5032506286326532513260322130 3 6 (-12912544200996) box12112_31_gram372 box12112_31_gram377
private theorem box12112_31_gram371_checked : box12112_31_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram370_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram371_run box12112_31_gram371_left_eq box12112_31_gram371_right_eq box12112_31_gram372_checked box12112_31_gram377_checked

private def box12112_31_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram370_right.bind (run row12112Orientation.signs 27 0x928686928632829692868632829686329271829672859183936292717521928672839183718372639362815286328132513292712130))).map Grid.toRows)
private def box12112_31_gram382_run0 : Option (Grid 12) := box12112_31_gram382_run0Rows.map Grid.ofRows
private theorem box12112_31_gram382_run0_eq : (box12112_31_gram370_right.bind (run row12112Orientation.signs 27 0x928686928632829692868632829686329271829672859183936292717521928672839183718372639362815286328132513292712130)) = box12112_31_gram382_run0 := by decide +kernel

private theorem box12112_31_gram382_run : box12112_31_gram370_right.bind (run row12112Orientation.signs 27 0x928686928632829692868632829686329271829672859183936292717521928672839183718372639362815286328132513292712130) = box12112_31_gram382_run0 :=
  box12112_31_gram382_run0_eq

def box12112_31_gram382 : Tree 12 := .close 27 0x928686928632829692868632829686329271829672859183936292717521928672839183718372639362815286328132513292712130
private theorem box12112_31_gram382_checked : box12112_31_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram382_run (by decide +kernel)

def box12112_31_gram370 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram371 box12112_31_gram382
private theorem box12112_31_gram370_checked : box12112_31_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram370_run box12112_31_gram370_left_eq box12112_31_gram370_right_eq box12112_31_gram371_checked box12112_31_gram382_checked

def box12112_31_gram368 : Tree 12 := .split 7 0x9362927186737263516265326132 2 8 (-142471575078896) box12112_31_gram369 box12112_31_gram370
private theorem box12112_31_gram368_checked : box12112_31_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram368_run box12112_31_gram368_left_eq box12112_31_gram368_right_eq box12112_31_gram369_checked box12112_31_gram370_checked

private def box12112_31_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram367_right.bind (run row12112Orientation.signs 8 0x86737263516350635162653261326032))).map Grid.toRows)
private def box12112_31_gram383_run0 : Option (Grid 12) := box12112_31_gram383_run0Rows.map Grid.ofRows
private theorem box12112_31_gram383_run0_eq : (box12112_31_gram367_right.bind (run row12112Orientation.signs 8 0x86737263516350635162653261326032)) = box12112_31_gram383_run0 := by decide +kernel

private theorem box12112_31_gram383_run : box12112_31_gram367_right.bind (run row12112Orientation.signs 8 0x86737263516350635162653261326032) = box12112_31_gram383_run0 :=
  box12112_31_gram383_run0_eq

private def box12112_31_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram383_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram383_left : Option (Grid 12) := box12112_31_gram383_leftRows.map Grid.ofRows
private theorem box12112_31_gram383_left_eq : splitChild? row12112Orientation.signs box12112_31_gram383_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram383_left := by decide +kernel

private def box12112_31_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram383_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram383_right : Option (Grid 12) := box12112_31_gram383_rightRows.map Grid.ofRows
private theorem box12112_31_gram383_right_eq : splitChild? row12112Orientation.signs box12112_31_gram383_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram383_right := by decide +kernel

private def box12112_31_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram383_left.bind (run row12112Orientation.signs 32 0x81969183938293628132613286902130329860989086936290628032603292719071213032989183936270329271213032987285918393629271752192867283718386328132))).map Grid.toRows)
private def box12112_31_gram384_run0 : Option (Grid 12) := box12112_31_gram384_run0Rows.map Grid.ofRows
private theorem box12112_31_gram384_run0_eq : (box12112_31_gram383_left.bind (run row12112Orientation.signs 32 0x81969183938293628132613286902130329860989086936290628032603292719071213032989183936270329271213032987285918393629271752192867283718386328132)) = box12112_31_gram384_run0 := by decide +kernel

private def box12112_31_gram384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram384_run0.bind (run row12112Orientation.signs 3 0x819691839382))).map Grid.toRows)
private def box12112_31_gram384_run32 : Option (Grid 12) := box12112_31_gram384_run32Rows.map Grid.ofRows
private theorem box12112_31_gram384_run32_eq : (box12112_31_gram384_run0.bind (run row12112Orientation.signs 3 0x819691839382)) = box12112_31_gram384_run32 := by decide +kernel

private theorem box12112_31_gram384_run : box12112_31_gram383_left.bind (run row12112Orientation.signs 35 0x81969183938293628132613286902130329860989086936290628032603292719071213032989183936270329271213032987285918393629271752192867283718386328132) = box12112_31_gram384_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x81969183938293628132613286902130329860989086936290628032603292719071213032989183936270329271213032987285918393629271752192867283718386328132 box12112_31_gram384_run0_eq (box12112_31_gram384_run32_eq)

def box12112_31_gram384 : Tree 12 := .close 35 0x81969183938293628132613286902130329860989086936290628032603292719071213032989183936270329271213032987285918393629271752192867283718386328132
private theorem box12112_31_gram384_checked : box12112_31_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram384_run (by decide +kernel)

private theorem box12112_31_gram385_run : box12112_31_gram383_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram383_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram383_right

private def box12112_31_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram383_right 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram385_left : Option (Grid 12) := box12112_31_gram385_leftRows.map Grid.ofRows
private theorem box12112_31_gram385_left_eq : splitChild? row12112Orientation.signs box12112_31_gram383_right 0 0 2 3 (65859129172348) false = box12112_31_gram385_left := by decide +kernel

private def box12112_31_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram383_right 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram385_right : Option (Grid 12) := box12112_31_gram385_rightRows.map Grid.ofRows
private theorem box12112_31_gram385_right_eq : splitChild? row12112Orientation.signs box12112_31_gram383_right 0 0 2 3 (65859129172348) true = box12112_31_gram385_right := by decide +kernel

private def box12112_31_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram385_left.bind (run row12112Orientation.signs 7 0x7285b16275217283813251322130))).map Grid.toRows)
private def box12112_31_gram386_run0 : Option (Grid 12) := box12112_31_gram386_run0Rows.map Grid.ofRows
private theorem box12112_31_gram386_run0_eq : (box12112_31_gram385_left.bind (run row12112Orientation.signs 7 0x7285b16275217283813251322130)) = box12112_31_gram386_run0 := by decide +kernel

private theorem box12112_31_gram386_run : box12112_31_gram385_left.bind (run row12112Orientation.signs 7 0x7285b16275217283813251322130) = box12112_31_gram386_run0 :=
  box12112_31_gram386_run0_eq

private def box12112_31_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram386_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram386_left : Option (Grid 12) := box12112_31_gram386_leftRows.map Grid.ofRows
private theorem box12112_31_gram386_left_eq : splitChild? row12112Orientation.signs box12112_31_gram386_run0 0 0 3 6 (10520234941155) false = box12112_31_gram386_left := by decide +kernel

private def box12112_31_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram386_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram386_right : Option (Grid 12) := box12112_31_gram386_rightRows.map Grid.ofRows
private theorem box12112_31_gram386_right_eq : splitChild? row12112Orientation.signs box12112_31_gram386_run0 0 0 3 6 (10520234941155) true = box12112_31_gram386_right := by decide +kernel

private def box12112_31_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram386_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_31_gram387_run0 : Option (Grid 12) := box12112_31_gram387_run0Rows.map Grid.ofRows
private theorem box12112_31_gram387_run0_eq : (box12112_31_gram386_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_31_gram387_run0 := by decide +kernel

private theorem box12112_31_gram387_run : box12112_31_gram386_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_31_gram387_run0 :=
  box12112_31_gram387_run0_eq

private def box12112_31_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram387_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram387_left : Option (Grid 12) := box12112_31_gram387_leftRows.map Grid.ofRows
private theorem box12112_31_gram387_left_eq : splitChild? row12112Orientation.signs box12112_31_gram387_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram387_left := by decide +kernel

private def box12112_31_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram387_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram387_right : Option (Grid 12) := box12112_31_gram387_rightRows.map Grid.ofRows
private theorem box12112_31_gram387_right_eq : splitChild? row12112Orientation.signs box12112_31_gram387_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram387_right := by decide +kernel

private def box12112_31_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram387_left.bind (run row12112Orientation.signs 18 0x907192868673706376327132728591839362906292717521768372837183815286328132))).map Grid.toRows)
private def box12112_31_gram388_run0 : Option (Grid 12) := box12112_31_gram388_run0Rows.map Grid.ofRows
private theorem box12112_31_gram388_run0_eq : (box12112_31_gram387_left.bind (run row12112Orientation.signs 18 0x907192868673706376327132728591839362906292717521768372837183815286328132)) = box12112_31_gram388_run0 := by decide +kernel

private theorem box12112_31_gram388_run : box12112_31_gram387_left.bind (run row12112Orientation.signs 18 0x907192868673706376327132728591839362906292717521768372837183815286328132) = box12112_31_gram388_run0 :=
  box12112_31_gram388_run0_eq

private def box12112_31_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram388_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram388_left : Option (Grid 12) := box12112_31_gram388_leftRows.map Grid.ofRows
private theorem box12112_31_gram388_left_eq : splitChild? row12112Orientation.signs box12112_31_gram388_run0 0 0 2 3 (59953624998288) false = box12112_31_gram388_left := by decide +kernel

private def box12112_31_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram388_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram388_right : Option (Grid 12) := box12112_31_gram388_rightRows.map Grid.ofRows
private theorem box12112_31_gram388_right_eq : splitChild? row12112Orientation.signs box12112_31_gram388_run0 0 0 2 3 (59953624998288) true = box12112_31_gram388_right := by decide +kernel

private def box12112_31_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram388_left.bind (run row12112Orientation.signs 29 0x61946481869081969086918393629062849192719071869092869183936290628652815280528632653281327132613251326032503292712130))).map Grid.toRows)
private def box12112_31_gram389_run0 : Option (Grid 12) := box12112_31_gram389_run0Rows.map Grid.ofRows
private theorem box12112_31_gram389_run0_eq : (box12112_31_gram388_left.bind (run row12112Orientation.signs 29 0x61946481869081969086918393629062849192719071869092869183936290628652815280528632653281327132613251326032503292712130)) = box12112_31_gram389_run0 := by decide +kernel

private theorem box12112_31_gram389_run : box12112_31_gram388_left.bind (run row12112Orientation.signs 29 0x61946481869081969086918393629062849192719071869092869183936290628652815280528632653281327132613251326032503292712130) = box12112_31_gram389_run0 :=
  box12112_31_gram389_run0_eq

def box12112_31_gram389 : Tree 12 := .close 29 0x61946481869081969086918393629062849192719071869092869183936290628652815280528632653281327132613251326032503292712130
private theorem box12112_31_gram389_checked : box12112_31_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram389_run (by decide +kernel)

private def box12112_31_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram388_right.bind (run row12112Orientation.signs 10 0x6198819691839382936281528632813261322130))).map Grid.toRows)
private def box12112_31_gram390_run0 : Option (Grid 12) := box12112_31_gram390_run0Rows.map Grid.ofRows
private theorem box12112_31_gram390_run0_eq : (box12112_31_gram388_right.bind (run row12112Orientation.signs 10 0x6198819691839382936281528632813261322130)) = box12112_31_gram390_run0 := by decide +kernel

private theorem box12112_31_gram390_run : box12112_31_gram388_right.bind (run row12112Orientation.signs 10 0x6198819691839382936281528632813261322130) = box12112_31_gram390_run0 :=
  box12112_31_gram390_run0_eq

def box12112_31_gram390 : Tree 12 := .close 10 0x6198819691839382936281528632813261322130
private theorem box12112_31_gram390_checked : box12112_31_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram390_run (by decide +kernel)

def box12112_31_gram388 : Tree 12 := .split 18 0x907192868673706376327132728591839362906292717521768372837183815286328132 2 3 (59953624998288) box12112_31_gram389 box12112_31_gram390
private theorem box12112_31_gram388_checked : box12112_31_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram388_run box12112_31_gram388_left_eq box12112_31_gram388_right_eq box12112_31_gram389_checked box12112_31_gram390_checked

private theorem box12112_31_gram391_run : box12112_31_gram387_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram387_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram387_right

private def box12112_31_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram387_right 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram391_left : Option (Grid 12) := box12112_31_gram391_leftRows.map Grid.ofRows
private theorem box12112_31_gram391_left_eq : splitChild? row12112Orientation.signs box12112_31_gram387_right 0 0 2 3 (59953624998288) false = box12112_31_gram391_left := by decide +kernel

private def box12112_31_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram387_right 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram391_right : Option (Grid 12) := box12112_31_gram391_rightRows.map Grid.ofRows
private theorem box12112_31_gram391_right_eq : splitChild? row12112Orientation.signs box12112_31_gram387_right 0 0 2 3 (59953624998288) true = box12112_31_gram391_right := by decide +kernel

private def box12112_31_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram391_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b372b172936292719286b263b37286326532713251327283b2635382865265322130))).map Grid.toRows)
private def box12112_31_gram392_run0 : Option (Grid 12) := box12112_31_gram392_run0Rows.map Grid.ofRows
private theorem box12112_31_gram392_run0_eq : (box12112_31_gram391_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b372b172936292719286b263b37286326532713251327283b2635382865265322130)) = box12112_31_gram392_run0 := by decide +kernel

private theorem box12112_31_gram392_run : box12112_31_gram391_left.bind (run row12112Orientation.signs 21 0xb1a5a1949183b563b372b172936292719286b263b37286326532713251327283b2635382865265322130) = box12112_31_gram392_run0 :=
  box12112_31_gram392_run0_eq

def box12112_31_gram392 : Tree 12 := .close 21 0xb1a5a1949183b563b372b172936292719286b263b37286326532713251327283b2635382865265322130
private theorem box12112_31_gram392_checked : box12112_31_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram391_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram392_run (by decide +kernel)

private def box12112_31_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram391_right.bind (run row12112Orientation.signs 32 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b3729362906286329271a2519286a19491838673b263b37293627632713270327283b263b3877285653251327521b860b0635382805286328132613251326032503292712130))).map Grid.toRows)
private def box12112_31_gram393_run0 : Option (Grid 12) := box12112_31_gram393_run0Rows.map Grid.ofRows
private theorem box12112_31_gram393_run0_eq : (box12112_31_gram391_right.bind (run row12112Orientation.signs 32 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b3729362906286329271a2519286a19491838673b263b37293627632713270327283b263b3877285653251327521b860b0635382805286328132613251326032503292712130)) = box12112_31_gram393_run0 := by decide +kernel

private def box12112_31_gram393_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram393_run0.bind (run row12112Orientation.signs 32 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b37293629062))).map Grid.toRows)
private def box12112_31_gram393_run32 : Option (Grid 12) := box12112_31_gram393_run32Rows.map Grid.ofRows
private theorem box12112_31_gram393_run32_eq : (box12112_31_gram393_run0.bind (run row12112Orientation.signs 32 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b37293629062)) = box12112_31_gram393_run32 := by decide +kernel

private def box12112_31_gram393_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram393_run32.bind (run row12112Orientation.signs 28 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391))).map Grid.toRows)
private def box12112_31_gram393_run64 : Option (Grid 12) := box12112_31_gram393_run64Rows.map Grid.ofRows
private theorem box12112_31_gram393_run64_eq : (box12112_31_gram393_run32.bind (run row12112Orientation.signs 28 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391)) = box12112_31_gram393_run64 := by decide +kernel

private theorem box12112_31_gram393_run : box12112_31_gram391_right.bind (run row12112Orientation.signs 92 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b3729362906286329271a2519286a19491838673b263b37293627632713270327283b263b3877285653251327521b860b0635382805286328132613251326032503292712130) = box12112_31_gram393_run64 :=
  run_from_eq row12112Orientation.signs 32 60 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b3729362906286329271a2519286a19491838673b263b37293627632713270327283b263b3877285653251327521b860b0635382805286328132613251326032503292712130 box12112_31_gram393_run0_eq (run_from_eq row12112Orientation.signs 32 28 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b37293629062 box12112_31_gram393_run32_eq (box12112_31_gram393_run64_eq))

def box12112_31_gram393 : Tree 12 := .close 92 0x634242b1b4614361b42143216490b48064804210429692869086b1a5a1946483b873b563b263b0638063a98265825182b372b17284914391408192719071b321869081969086b1a5a1949183b563b263a982b37293629062b1328132849192719071a2519286a1949183b26381638063a982b3729362906286329271a2519286a19491838673b263b37293627632713270327283b263b3877285653251327521b860b0635382805286328132613251326032503292712130
private theorem box12112_31_gram393_checked : box12112_31_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram391_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram393_run (by decide +kernel)

def box12112_31_gram391 : Tree 12 := .split 0 0x0 2 3 (59953624998288) box12112_31_gram392 box12112_31_gram393
private theorem box12112_31_gram391_checked : box12112_31_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram387_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram391_run box12112_31_gram391_left_eq box12112_31_gram391_right_eq box12112_31_gram392_checked box12112_31_gram393_checked

def box12112_31_gram387 : Tree 12 := .split 1 0x6032 2 8 (-131267027983806) box12112_31_gram388 box12112_31_gram391
private theorem box12112_31_gram387_checked : box12112_31_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram387_run box12112_31_gram387_left_eq box12112_31_gram387_right_eq box12112_31_gram388_checked box12112_31_gram391_checked

private def box12112_31_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram386_right.bind (run row12112Orientation.signs 5 0x93629271918393629271))).map Grid.toRows)
private def box12112_31_gram394_run0 : Option (Grid 12) := box12112_31_gram394_run0Rows.map Grid.ofRows
private theorem box12112_31_gram394_run0_eq : (box12112_31_gram386_right.bind (run row12112Orientation.signs 5 0x93629271918393629271)) = box12112_31_gram394_run0 := by decide +kernel

private theorem box12112_31_gram394_run : box12112_31_gram386_right.bind (run row12112Orientation.signs 5 0x93629271918393629271) = box12112_31_gram394_run0 :=
  box12112_31_gram394_run0_eq

private def box12112_31_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram394_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram394_left : Option (Grid 12) := box12112_31_gram394_leftRows.map Grid.ofRows
private theorem box12112_31_gram394_left_eq : splitChild? row12112Orientation.signs box12112_31_gram394_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram394_left := by decide +kernel

private def box12112_31_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram394_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram394_right : Option (Grid 12) := box12112_31_gram394_rightRows.map Grid.ofRows
private theorem box12112_31_gram394_right_eq : splitChild? row12112Orientation.signs box12112_31_gram394_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram394_right := by decide +kernel

private def box12112_31_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram394_left.bind (run row12112Orientation.signs 9 0x728575217285a19472839183718381528132))).map Grid.toRows)
private def box12112_31_gram395_run0 : Option (Grid 12) := box12112_31_gram395_run0Rows.map Grid.ofRows
private theorem box12112_31_gram395_run0_eq : (box12112_31_gram394_left.bind (run row12112Orientation.signs 9 0x728575217285a19472839183718381528132)) = box12112_31_gram395_run0 := by decide +kernel

private theorem box12112_31_gram395_run : box12112_31_gram394_left.bind (run row12112Orientation.signs 9 0x728575217285a19472839183718381528132) = box12112_31_gram395_run0 :=
  box12112_31_gram395_run0_eq

private def box12112_31_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram395_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram395_left : Option (Grid 12) := box12112_31_gram395_leftRows.map Grid.ofRows
private theorem box12112_31_gram395_left_eq : splitChild? row12112Orientation.signs box12112_31_gram395_run0 0 0 2 3 (59953624998288) false = box12112_31_gram395_left := by decide +kernel

private def box12112_31_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram395_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram395_right : Option (Grid 12) := box12112_31_gram395_rightRows.map Grid.ofRows
private theorem box12112_31_gram395_right_eq : splitChild? row12112Orientation.signs box12112_31_gram395_run0 0 0 2 3 (59953624998288) true = box12112_31_gram395_right := by decide +kernel

private def box12112_31_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram395_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031439192719183b2634253b37293627132927154617283b2638152653281327132613251322130))).map Grid.toRows)
private def box12112_31_gram396_run0 : Option (Grid 12) := box12112_31_gram396_run0Rows.map Grid.ofRows
private theorem box12112_31_gram396_run0_eq : (box12112_31_gram395_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031439192719183b2634253b37293627132927154617283b2638152653281327132613251322130)) = box12112_31_gram396_run0 := by decide +kernel

private def box12112_31_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram396_run0.bind (run row12112Orientation.signs 3 0xb263b372b263))).map Grid.toRows)
private def box12112_31_gram396_run32 : Option (Grid 12) := box12112_31_gram396_run32Rows.map Grid.ofRows
private theorem box12112_31_gram396_run32_eq : (box12112_31_gram396_run0.bind (run row12112Orientation.signs 3 0xb263b372b263)) = box12112_31_gram396_run32 := by decide +kernel

private theorem box12112_31_gram396_run : box12112_31_gram395_left.bind (run row12112Orientation.signs 35 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031439192719183b2634253b37293627132927154617283b2638152653281327132613251322130) = box12112_31_gram396_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031439192719183b2634253b37293627132927154617283b2638152653281327132613251322130 box12112_31_gram396_run0_eq (box12112_31_gram396_run32_eq)

private def box12112_31_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram396_run32 0 0 3 6 (16378429726693) false).map Grid.toRows)
private def box12112_31_gram396_left : Option (Grid 12) := box12112_31_gram396_leftRows.map Grid.ofRows
private theorem box12112_31_gram396_left_eq : splitChild? row12112Orientation.signs box12112_31_gram396_run32 0 0 3 6 (16378429726693) false = box12112_31_gram396_left := by decide +kernel

private def box12112_31_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram396_run32 0 0 3 6 (16378429726693) true).map Grid.toRows)
private def box12112_31_gram396_right : Option (Grid 12) := box12112_31_gram396_rightRows.map Grid.ofRows
private theorem box12112_31_gram396_right_eq : splitChild? row12112Orientation.signs box12112_31_gram396_run32 0 0 3 6 (16378429726693) true = box12112_31_gram396_right := by decide +kernel

private def box12112_31_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram396_left.bind (run row12112Orientation.signs 25 0x61946491648164518690648054ba9183b5639362b432849143919071928691838673b2637063936290628632763261326032))).map Grid.toRows)
private def box12112_31_gram397_run0 : Option (Grid 12) := box12112_31_gram397_run0Rows.map Grid.ofRows
private theorem box12112_31_gram397_run0_eq : (box12112_31_gram396_left.bind (run row12112Orientation.signs 25 0x61946491648164518690648054ba9183b5639362b432849143919071928691838673b2637063936290628632763261326032)) = box12112_31_gram397_run0 := by decide +kernel

private theorem box12112_31_gram397_run : box12112_31_gram396_left.bind (run row12112Orientation.signs 25 0x61946491648164518690648054ba9183b5639362b432849143919071928691838673b2637063936290628632763261326032) = box12112_31_gram397_run0 :=
  box12112_31_gram397_run0_eq

def box12112_31_gram397 : Tree 12 := .close 25 0x61946491648164518690648054ba9183b5639362b432849143919071928691838673b2637063936290628632763261326032
private theorem box12112_31_gram397_checked : box12112_31_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram397_run (by decide +kernel)

private def box12112_31_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram396_right.bind (run row12112Orientation.signs 30 0x21b442b3b463b26342636453b372b432436164514251b321432154bab1a5b563b263b372b4324391b321b1a59183b563b263b37293626532b1326132))).map Grid.toRows)
private def box12112_31_gram398_run0 : Option (Grid 12) := box12112_31_gram398_run0Rows.map Grid.ofRows
private theorem box12112_31_gram398_run0_eq : (box12112_31_gram396_right.bind (run row12112Orientation.signs 30 0x21b442b3b463b26342636453b372b432436164514251b321432154bab1a5b563b263b372b4324391b321b1a59183b563b263b37293626532b1326132)) = box12112_31_gram398_run0 := by decide +kernel

private theorem box12112_31_gram398_run : box12112_31_gram396_right.bind (run row12112Orientation.signs 30 0x21b442b3b463b26342636453b372b432436164514251b321432154bab1a5b563b263b372b4324391b321b1a59183b563b263b37293626532b1326132) = box12112_31_gram398_run0 :=
  box12112_31_gram398_run0_eq

def box12112_31_gram398 : Tree 12 := .close 30 0x21b442b3b463b26342636453b372b432436164514251b321432154bab1a5b563b263b372b4324391b321b1a59183b563b263b37293626532b1326132
private theorem box12112_31_gram398_checked : box12112_31_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram398_run (by decide +kernel)

def box12112_31_gram396 : Tree 12 := .split 35 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031439192719183b2634253b37293627132927154617283b2638152653281327132613251322130 3 6 (16378429726693) box12112_31_gram397 box12112_31_gram398
private theorem box12112_31_gram396_checked : box12112_31_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram395_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram396_run box12112_31_gram396_left_eq box12112_31_gram396_right_eq box12112_31_gram397_checked box12112_31_gram398_checked

private def box12112_31_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram395_right.bind (run row12112Orientation.signs 21 0x864186216198819686928491927192867283918371838673936281528632763281326132513292712130))).map Grid.toRows)
private def box12112_31_gram399_run0 : Option (Grid 12) := box12112_31_gram399_run0Rows.map Grid.ofRows
private theorem box12112_31_gram399_run0_eq : (box12112_31_gram395_right.bind (run row12112Orientation.signs 21 0x864186216198819686928491927192867283918371838673936281528632763281326132513292712130)) = box12112_31_gram399_run0 := by decide +kernel

private theorem box12112_31_gram399_run : box12112_31_gram395_right.bind (run row12112Orientation.signs 21 0x864186216198819686928491927192867283918371838673936281528632763281326132513292712130) = box12112_31_gram399_run0 :=
  box12112_31_gram399_run0_eq

def box12112_31_gram399 : Tree 12 := .close 21 0x864186216198819686928491927192867283918371838673936281528632763281326132513292712130
private theorem box12112_31_gram399_checked : box12112_31_gram399.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram395_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram399_run (by decide +kernel)

def box12112_31_gram395 : Tree 12 := .split 9 0x728575217285a19472839183718381528132 2 3 (59953624998288) box12112_31_gram396 box12112_31_gram399
private theorem box12112_31_gram395_checked : box12112_31_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram394_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram395_run box12112_31_gram395_left_eq box12112_31_gram395_right_eq box12112_31_gram396_checked box12112_31_gram399_checked

private def box12112_31_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram394_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_31_gram400_run0 : Option (Grid 12) := box12112_31_gram400_run0Rows.map Grid.ofRows
private theorem box12112_31_gram400_run0_eq : (box12112_31_gram394_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_31_gram400_run0 := by decide +kernel

private theorem box12112_31_gram400_run : box12112_31_gram394_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_31_gram400_run0 :=
  box12112_31_gram400_run0_eq

private def box12112_31_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram400_run0 0 0 2 3 (59953624998288) false).map Grid.toRows)
private def box12112_31_gram400_left : Option (Grid 12) := box12112_31_gram400_leftRows.map Grid.ofRows
private theorem box12112_31_gram400_left_eq : splitChild? row12112Orientation.signs box12112_31_gram400_run0 0 0 2 3 (59953624998288) false = box12112_31_gram400_left := by decide +kernel

private def box12112_31_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram400_run0 0 0 2 3 (59953624998288) true).map Grid.toRows)
private def box12112_31_gram400_right : Option (Grid 12) := box12112_31_gram400_rightRows.map Grid.ofRows
private theorem box12112_31_gram400_right_eq : splitChild? row12112Orientation.signs box12112_31_gram400_run0 0 0 2 3 (59953624998288) true = box12112_31_gram400_right := by decide +kernel

private def box12112_31_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram400_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b37293626532813271325132b27676837283538286322130))).map Grid.toRows)
private def box12112_31_gram401_run0 : Option (Grid 12) := box12112_31_gram401_run0Rows.map Grid.ofRows
private theorem box12112_31_gram401_run0_eq : (box12112_31_gram400_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b37293626532813271325132b27676837283538286322130)) = box12112_31_gram401_run0 := by decide +kernel

private theorem box12112_31_gram401_run : box12112_31_gram400_left.bind (run row12112Orientation.signs 18 0x21b7b1a5a1949183b563b263b37293626532813271325132b27676837283538286322130) = box12112_31_gram401_run0 :=
  box12112_31_gram401_run0_eq

def box12112_31_gram401 : Tree 12 := .close 18 0x21b7b1a5a1949183b563b263b37293626532813271325132b27676837283538286322130
private theorem box12112_31_gram401_checked : box12112_31_gram401.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram400_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram401_run (by decide +kernel)

private def box12112_31_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram400_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563a982b372b172a1529271a2b7b263b372a721b263b3727132a251a19472839183b263b387728551327521b860b06353829362863265328132513260322130))).map Grid.toRows)
private def box12112_31_gram402_run0 : Option (Grid 12) := box12112_31_gram402_run0Rows.map Grid.ofRows
private theorem box12112_31_gram402_run0_eq : (box12112_31_gram400_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b563a982b372b172a1529271a2b7b263b372a721b263b3727132a251a19472839183b263b387728551327521b860b06353829362863265328132513260322130)) = box12112_31_gram402_run0 := by decide +kernel

private def box12112_31_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram402_run0.bind (run row12112Orientation.signs 3 0x51bab1a5a194))).map Grid.toRows)
private def box12112_31_gram402_run32 : Option (Grid 12) := box12112_31_gram402_run32Rows.map Grid.ofRows
private theorem box12112_31_gram402_run32_eq : (box12112_31_gram402_run0.bind (run row12112Orientation.signs 3 0x51bab1a5a194)) = box12112_31_gram402_run32 := by decide +kernel

private theorem box12112_31_gram402_run : box12112_31_gram400_right.bind (run row12112Orientation.signs 35 0x51bab1a5a194b563a982b372b172a1529271a2b7b263b372a721b263b3727132a251a19472839183b263b387728551327521b860b06353829362863265328132513260322130) = box12112_31_gram402_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a5a194b563a982b372b172a1529271a2b7b263b372a721b263b3727132a251a19472839183b263b387728551327521b860b06353829362863265328132513260322130 box12112_31_gram402_run0_eq (box12112_31_gram402_run32_eq)

def box12112_31_gram402 : Tree 12 := .close 35 0x51bab1a5a194b563a982b372b172a1529271a2b7b263b372a721b263b3727132a251a19472839183b263b387728551327521b860b06353829362863265328132513260322130
private theorem box12112_31_gram402_checked : box12112_31_gram402.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram400_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram402_run (by decide +kernel)

def box12112_31_gram400 : Tree 12 := .split 2 0x86526532 2 3 (59953624998288) box12112_31_gram401 box12112_31_gram402
private theorem box12112_31_gram400_checked : box12112_31_gram400.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram394_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram400_run box12112_31_gram400_left_eq box12112_31_gram400_right_eq box12112_31_gram401_checked box12112_31_gram402_checked

def box12112_31_gram394 : Tree 12 := .split 5 0x93629271918393629271 2 8 (-131267027983806) box12112_31_gram395 box12112_31_gram400
private theorem box12112_31_gram394_checked : box12112_31_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram394_run box12112_31_gram394_left_eq box12112_31_gram394_right_eq box12112_31_gram395_checked box12112_31_gram400_checked

def box12112_31_gram386 : Tree 12 := .split 7 0x7285b16275217283813251322130 3 6 (10520234941155) box12112_31_gram387 box12112_31_gram394
private theorem box12112_31_gram386_checked : box12112_31_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram385_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram386_run box12112_31_gram386_left_eq box12112_31_gram386_right_eq box12112_31_gram387_checked box12112_31_gram394_checked

private def box12112_31_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram385_right.bind (run row12112Orientation.signs 11 0x72857632927175217283718342538152813251322130))).map Grid.toRows)
private def box12112_31_gram403_run0 : Option (Grid 12) := box12112_31_gram403_run0Rows.map Grid.ofRows
private theorem box12112_31_gram403_run0_eq : (box12112_31_gram385_right.bind (run row12112Orientation.signs 11 0x72857632927175217283718342538152813251322130)) = box12112_31_gram403_run0 := by decide +kernel

private theorem box12112_31_gram403_run : box12112_31_gram385_right.bind (run row12112Orientation.signs 11 0x72857632927175217283718342538152813251322130) = box12112_31_gram403_run0 :=
  box12112_31_gram403_run0_eq

private def box12112_31_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram403_run0 0 0 3 6 (10520234941155) false).map Grid.toRows)
private def box12112_31_gram403_left : Option (Grid 12) := box12112_31_gram403_leftRows.map Grid.ofRows
private theorem box12112_31_gram403_left_eq : splitChild? row12112Orientation.signs box12112_31_gram403_run0 0 0 3 6 (10520234941155) false = box12112_31_gram403_left := by decide +kernel

private def box12112_31_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram403_run0 0 0 3 6 (10520234941155) true).map Grid.toRows)
private def box12112_31_gram403_right : Option (Grid 12) := box12112_31_gram403_rightRows.map Grid.ofRows
private theorem box12112_31_gram403_right_eq : splitChild? row12112Orientation.signs box12112_31_gram403_run0 0 0 3 6 (10520234941155) true = box12112_31_gram403_right := by decide +kernel

private def box12112_31_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram403_left.bind (run row12112Orientation.signs 8 0x93629271706376838673863261326032))).map Grid.toRows)
private def box12112_31_gram404_run0 : Option (Grid 12) := box12112_31_gram404_run0Rows.map Grid.ofRows
private theorem box12112_31_gram404_run0_eq : (box12112_31_gram403_left.bind (run row12112Orientation.signs 8 0x93629271706376838673863261326032)) = box12112_31_gram404_run0 := by decide +kernel

private theorem box12112_31_gram404_run : box12112_31_gram403_left.bind (run row12112Orientation.signs 8 0x93629271706376838673863261326032) = box12112_31_gram404_run0 :=
  box12112_31_gram404_run0_eq

private def box12112_31_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram404_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram404_left : Option (Grid 12) := box12112_31_gram404_leftRows.map Grid.ofRows
private theorem box12112_31_gram404_left_eq : splitChild? row12112Orientation.signs box12112_31_gram404_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram404_left := by decide +kernel

private def box12112_31_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram404_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram404_right : Option (Grid 12) := box12112_31_gram404_rightRows.map Grid.ofRows
private theorem box12112_31_gram404_right_eq : splitChild? row12112Orientation.signs box12112_31_gram404_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram404_right := by decide +kernel

private def box12112_31_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram404_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_31_gram405_run0 : Option (Grid 12) := box12112_31_gram405_run0Rows.map Grid.ofRows
private theorem box12112_31_gram405_run0_eq : (box12112_31_gram404_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_31_gram405_run0 := by decide +kernel

private theorem box12112_31_gram405_run : box12112_31_gram404_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_31_gram405_run0 :=
  box12112_31_gram405_run0_eq

def box12112_31_gram405 : Tree 12 := .close 2 0x82968632
private theorem box12112_31_gram405_checked : box12112_31_gram405.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram404_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram405_run (by decide +kernel)

private def box12112_31_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram404_right.bind (run row12112Orientation.signs 32 0x6321619881966194648384914391869090869183816380638692938293629062927190719286918371838163869093629062927190719031928672859183718381528132))).map Grid.toRows)
private def box12112_31_gram406_run0 : Option (Grid 12) := box12112_31_gram406_run0Rows.map Grid.ofRows
private theorem box12112_31_gram406_run0_eq : (box12112_31_gram404_right.bind (run row12112Orientation.signs 32 0x6321619881966194648384914391869090869183816380638692938293629062927190719286918371838163869093629062927190719031928672859183718381528132)) = box12112_31_gram406_run0 := by decide +kernel

private def box12112_31_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram406_run0.bind (run row12112Orientation.signs 2 0x63216198))).map Grid.toRows)
private def box12112_31_gram406_run32 : Option (Grid 12) := box12112_31_gram406_run32Rows.map Grid.ofRows
private theorem box12112_31_gram406_run32_eq : (box12112_31_gram406_run0.bind (run row12112Orientation.signs 2 0x63216198)) = box12112_31_gram406_run32 := by decide +kernel

private theorem box12112_31_gram406_run : box12112_31_gram404_right.bind (run row12112Orientation.signs 34 0x6321619881966194648384914391869090869183816380638692938293629062927190719286918371838163869093629062927190719031928672859183718381528132) = box12112_31_gram406_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6321619881966194648384914391869090869183816380638692938293629062927190719286918371838163869093629062927190719031928672859183718381528132 box12112_31_gram406_run0_eq (box12112_31_gram406_run32_eq)

def box12112_31_gram406 : Tree 12 := .close 34 0x6321619881966194648384914391869090869183816380638692938293629062927190719286918371838163869093629062927190719031928672859183718381528132
private theorem box12112_31_gram406_checked : box12112_31_gram406.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram404_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram406_run (by decide +kernel)

def box12112_31_gram404 : Tree 12 := .split 8 0x93629271706376838673863261326032 2 8 (-131267027983806) box12112_31_gram405 box12112_31_gram406
private theorem box12112_31_gram404_checked : box12112_31_gram404.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram403_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram404_run box12112_31_gram404_left_eq box12112_31_gram404_right_eq box12112_31_gram405_checked box12112_31_gram406_checked

private def box12112_31_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram403_right.bind (run row12112Orientation.signs 8 0x92719183867370639362906261326032))).map Grid.toRows)
private def box12112_31_gram407_run0 : Option (Grid 12) := box12112_31_gram407_run0Rows.map Grid.ofRows
private theorem box12112_31_gram407_run0_eq : (box12112_31_gram403_right.bind (run row12112Orientation.signs 8 0x92719183867370639362906261326032)) = box12112_31_gram407_run0 := by decide +kernel

private theorem box12112_31_gram407_run : box12112_31_gram403_right.bind (run row12112Orientation.signs 8 0x92719183867370639362906261326032) = box12112_31_gram407_run0 :=
  box12112_31_gram407_run0_eq

private def box12112_31_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram407_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram407_left : Option (Grid 12) := box12112_31_gram407_leftRows.map Grid.ofRows
private theorem box12112_31_gram407_left_eq : splitChild? row12112Orientation.signs box12112_31_gram407_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram407_left := by decide +kernel

private def box12112_31_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram407_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram407_right : Option (Grid 12) := box12112_31_gram407_rightRows.map Grid.ofRows
private theorem box12112_31_gram407_right_eq : splitChild? row12112Orientation.signs box12112_31_gram407_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram407_right := by decide +kernel

private def box12112_31_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram407_left.bind (run row12112Orientation.signs 13 0x2187829681969286728575837283918371839382538286328132))).map Grid.toRows)
private def box12112_31_gram408_run0 : Option (Grid 12) := box12112_31_gram408_run0Rows.map Grid.ofRows
private theorem box12112_31_gram408_run0_eq : (box12112_31_gram407_left.bind (run row12112Orientation.signs 13 0x2187829681969286728575837283918371839382538286328132)) = box12112_31_gram408_run0 := by decide +kernel

private theorem box12112_31_gram408_run : box12112_31_gram407_left.bind (run row12112Orientation.signs 13 0x2187829681969286728575837283918371839382538286328132) = box12112_31_gram408_run0 :=
  box12112_31_gram408_run0_eq

def box12112_31_gram408 : Tree 12 := .close 13 0x2187829681969286728575837283918371839382538286328132
private theorem box12112_31_gram408_checked : box12112_31_gram408.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram407_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram408_run (by decide +kernel)

private def box12112_31_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram407_right.bind (run row12112Orientation.signs 1 0x9071))).map Grid.toRows)
private def box12112_31_gram409_run0 : Option (Grid 12) := box12112_31_gram409_run0Rows.map Grid.ofRows
private theorem box12112_31_gram409_run0_eq : (box12112_31_gram407_right.bind (run row12112Orientation.signs 1 0x9071)) = box12112_31_gram409_run0 := by decide +kernel

private theorem box12112_31_gram409_run : box12112_31_gram407_right.bind (run row12112Orientation.signs 1 0x9071) = box12112_31_gram409_run0 :=
  box12112_31_gram409_run0_eq

private def box12112_31_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram409_run0 0 0 2 3 (71764633346408) false).map Grid.toRows)
private def box12112_31_gram409_left : Option (Grid 12) := box12112_31_gram409_leftRows.map Grid.ofRows
private theorem box12112_31_gram409_left_eq : splitChild? row12112Orientation.signs box12112_31_gram409_run0 0 0 2 3 (71764633346408) false = box12112_31_gram409_left := by decide +kernel

private def box12112_31_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram409_run0 0 0 2 3 (71764633346408) true).map Grid.toRows)
private def box12112_31_gram409_right : Option (Grid 12) := box12112_31_gram409_rightRows.map Grid.ofRows
private theorem box12112_31_gram409_right_eq : splitChild? row12112Orientation.signs box12112_31_gram409_run0 0 0 2 3 (71764633346408) true = box12112_31_gram409_right := by decide +kernel

private def box12112_31_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram409_left.bind (run row12112Orientation.signs 32 0x632161946481869064308163845390629071403143218690928670637632439190719031869042107283918371837063936290628152805286327632813261325132603250322130))).map Grid.toRows)
private def box12112_31_gram410_run0 : Option (Grid 12) := box12112_31_gram410_run0Rows.map Grid.ofRows
private theorem box12112_31_gram410_run0_eq : (box12112_31_gram409_left.bind (run row12112Orientation.signs 32 0x632161946481869064308163845390629071403143218690928670637632439190719031869042107283918371837063936290628152805286327632813261325132603250322130)) = box12112_31_gram410_run0 := by decide +kernel

private def box12112_31_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram410_run0.bind (run row12112Orientation.signs 4 0x6321619464818690))).map Grid.toRows)
private def box12112_31_gram410_run32 : Option (Grid 12) := box12112_31_gram410_run32Rows.map Grid.ofRows
private theorem box12112_31_gram410_run32_eq : (box12112_31_gram410_run0.bind (run row12112Orientation.signs 4 0x6321619464818690)) = box12112_31_gram410_run32 := by decide +kernel

private theorem box12112_31_gram410_run : box12112_31_gram409_left.bind (run row12112Orientation.signs 36 0x632161946481869064308163845390629071403143218690928670637632439190719031869042107283918371837063936290628152805286327632813261325132603250322130) = box12112_31_gram410_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x632161946481869064308163845390629071403143218690928670637632439190719031869042107283918371837063936290628152805286327632813261325132603250322130 box12112_31_gram410_run0_eq (box12112_31_gram410_run32_eq)

def box12112_31_gram410 : Tree 12 := .close 36 0x632161946481869064308163845390629071403143218690928670637632439190719031869042107283918371837063936290628152805286327632813261325132603250322130
private theorem box12112_31_gram410_checked : box12112_31_gram410.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram409_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram410_run (by decide +kernel)

private def box12112_31_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram409_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130))).map Grid.toRows)
private def box12112_31_gram411_run0 : Option (Grid 12) := box12112_31_gram411_run0Rows.map Grid.ofRows
private theorem box12112_31_gram411_run0_eq : (box12112_31_gram409_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130)) = box12112_31_gram411_run0 := by decide +kernel

private theorem box12112_31_gram411_run : box12112_31_gram409_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130) = box12112_31_gram411_run0 :=
  box12112_31_gram411_run0_eq

def box12112_31_gram411 : Tree 12 := .close 12 0x819681939183869293629271928672838632813261322130
private theorem box12112_31_gram411_checked : box12112_31_gram411.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram409_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram411_run (by decide +kernel)

def box12112_31_gram409 : Tree 12 := .split 1 0x9071 2 3 (71764633346408) box12112_31_gram410 box12112_31_gram411
private theorem box12112_31_gram409_checked : box12112_31_gram409.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram407_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram409_run box12112_31_gram409_left_eq box12112_31_gram409_right_eq box12112_31_gram410_checked box12112_31_gram411_checked

def box12112_31_gram407 : Tree 12 := .split 8 0x92719183867370639362906261326032 2 8 (-131267027983806) box12112_31_gram408 box12112_31_gram409
private theorem box12112_31_gram407_checked : box12112_31_gram407.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram403_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram407_run box12112_31_gram407_left_eq box12112_31_gram407_right_eq box12112_31_gram408_checked box12112_31_gram409_checked

def box12112_31_gram403 : Tree 12 := .split 11 0x72857632927175217283718342538152813251322130 3 6 (10520234941155) box12112_31_gram404 box12112_31_gram407
private theorem box12112_31_gram403_checked : box12112_31_gram403.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram385_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram403_run box12112_31_gram403_left_eq box12112_31_gram403_right_eq box12112_31_gram404_checked box12112_31_gram407_checked

def box12112_31_gram385 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram386 box12112_31_gram403
private theorem box12112_31_gram385_checked : box12112_31_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram383_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram385_run box12112_31_gram385_left_eq box12112_31_gram385_right_eq box12112_31_gram386_checked box12112_31_gram403_checked

def box12112_31_gram383 : Tree 12 := .split 8 0x86737263516350635162653261326032 2 8 (-142471575078896) box12112_31_gram384 box12112_31_gram385
private theorem box12112_31_gram383_checked : box12112_31_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram383_run box12112_31_gram383_left_eq box12112_31_gram383_right_eq box12112_31_gram384_checked box12112_31_gram385_checked

def box12112_31_gram367 : Tree 12 := .split 2 0x72832130 3 6 (-1196154629920) box12112_31_gram368 box12112_31_gram383
theorem box12112_31_gram367_checked : box12112_31_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram197_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram367_run box12112_31_gram367_left_eq box12112_31_gram367_right_eq box12112_31_gram368_checked box12112_31_gram383_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
