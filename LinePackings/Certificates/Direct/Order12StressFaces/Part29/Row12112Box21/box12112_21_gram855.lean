module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram765_right.bind (run row12112Orientation.signs 19 0x4210321021303210728321303210213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_21_gram855_run0 : Option (Grid 12) := box12112_21_gram855_run0Rows.map Grid.ofRows
private theorem box12112_21_gram855_run0_eq : (box12112_21_gram765_right.bind (run row12112Orientation.signs 19 0x4210321021303210728321303210213032102130321021303210613021303210603272302130)) = box12112_21_gram855_run0 := by decide +kernel

private theorem box12112_21_gram855_run : box12112_21_gram765_right.bind (run row12112Orientation.signs 19 0x4210321021303210728321303210213032102130321021303210613021303210603272302130) = box12112_21_gram855_run0 :=
  box12112_21_gram855_run0_eq

private def box12112_21_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram855_run0 0 0 3 6 (65466274463128) false).map Grid.toRows)
private def box12112_21_gram855_left : Option (Grid 12) := box12112_21_gram855_leftRows.map Grid.ofRows
private theorem box12112_21_gram855_left_eq : splitChild? row12112Orientation.signs box12112_21_gram855_run0 0 0 3 6 (65466274463128) false = box12112_21_gram855_left := by decide +kernel

private def box12112_21_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram855_run0 0 0 3 6 (65466274463128) true).map Grid.toRows)
private def box12112_21_gram855_right : Option (Grid 12) := box12112_21_gram855_rightRows.map Grid.ofRows
private theorem box12112_21_gram855_right_eq : splitChild? row12112Orientation.signs box12112_21_gram855_run0 0 0 3 6 (65466274463128) true = box12112_21_gram855_right := by decide +kernel

private def box12112_21_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram855_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032))).map Grid.toRows)
private def box12112_21_gram856_run0 : Option (Grid 12) := box12112_21_gram856_run0Rows.map Grid.ofRows
private theorem box12112_21_gram856_run0_eq : (box12112_21_gram855_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032)) = box12112_21_gram856_run0 := by decide +kernel

private theorem box12112_21_gram856_run : box12112_21_gram855_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032) = box12112_21_gram856_run0 :=
  box12112_21_gram856_run0_eq

private def box12112_21_gram856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram856_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram856_left : Option (Grid 12) := box12112_21_gram856_leftRows.map Grid.ofRows
private theorem box12112_21_gram856_left_eq : splitChild? row12112Orientation.signs box12112_21_gram856_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram856_left := by decide +kernel

private def box12112_21_gram856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram856_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram856_right : Option (Grid 12) := box12112_21_gram856_rightRows.map Grid.ofRows
private theorem box12112_21_gram856_right_eq : splitChild? row12112Orientation.signs box12112_21_gram856_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram856_right := by decide +kernel

private def box12112_21_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram856_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram857_run0 : Option (Grid 12) := box12112_21_gram857_run0Rows.map Grid.ofRows
private theorem box12112_21_gram857_run0_eq : (box12112_21_gram856_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram857_run0 := by decide +kernel

private theorem box12112_21_gram857_run : box12112_21_gram856_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram857_run0 :=
  box12112_21_gram857_run0_eq

private def box12112_21_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram857_run0 0 0 3 6 (41735373854520) false).map Grid.toRows)
private def box12112_21_gram857_left : Option (Grid 12) := box12112_21_gram857_leftRows.map Grid.ofRows
private theorem box12112_21_gram857_left_eq : splitChild? row12112Orientation.signs box12112_21_gram857_run0 0 0 3 6 (41735373854520) false = box12112_21_gram857_left := by decide +kernel

private def box12112_21_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram857_run0 0 0 3 6 (41735373854520) true).map Grid.toRows)
private def box12112_21_gram857_right : Option (Grid 12) := box12112_21_gram857_rightRows.map Grid.ofRows
private theorem box12112_21_gram857_right_eq : splitChild? row12112Orientation.signs box12112_21_gram857_run0 0 0 3 6 (41735373854520) true = box12112_21_gram857_right := by decide +kernel

private def box12112_21_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram857_left.bind (run row12112Orientation.signs 1 0x9271))).map Grid.toRows)
private def box12112_21_gram858_run0 : Option (Grid 12) := box12112_21_gram858_run0Rows.map Grid.ofRows
private theorem box12112_21_gram858_run0_eq : (box12112_21_gram857_left.bind (run row12112Orientation.signs 1 0x9271)) = box12112_21_gram858_run0 := by decide +kernel

private theorem box12112_21_gram858_run : box12112_21_gram857_left.bind (run row12112Orientation.signs 1 0x9271) = box12112_21_gram858_run0 :=
  box12112_21_gram858_run0_eq

private def box12112_21_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram858_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram858_left : Option (Grid 12) := box12112_21_gram858_leftRows.map Grid.ofRows
private theorem box12112_21_gram858_left_eq : splitChild? row12112Orientation.signs box12112_21_gram858_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram858_left := by decide +kernel

private def box12112_21_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram858_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram858_right : Option (Grid 12) := box12112_21_gram858_rightRows.map Grid.ofRows
private theorem box12112_21_gram858_right_eq : splitChild? row12112Orientation.signs box12112_21_gram858_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram858_right := by decide +kernel

private def box12112_21_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram858_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_21_gram859_run0 : Option (Grid 12) := box12112_21_gram859_run0Rows.map Grid.ofRows
private theorem box12112_21_gram859_run0_eq : (box12112_21_gram858_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_21_gram859_run0 := by decide +kernel

private theorem box12112_21_gram859_run : box12112_21_gram858_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_21_gram859_run0 :=
  box12112_21_gram859_run0_eq

private def box12112_21_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram859_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram859_left : Option (Grid 12) := box12112_21_gram859_leftRows.map Grid.ofRows
private theorem box12112_21_gram859_left_eq : splitChild? row12112Orientation.signs box12112_21_gram859_run0 0 0 3 6 (29869923550216) false = box12112_21_gram859_left := by decide +kernel

private def box12112_21_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram859_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram859_right : Option (Grid 12) := box12112_21_gram859_rightRows.map Grid.ofRows
private theorem box12112_21_gram859_right_eq : splitChild? row12112Orientation.signs box12112_21_gram859_run0 0 0 3 6 (29869923550216) true = box12112_21_gram859_right := by decide +kernel

private def box12112_21_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram859_left.bind (run row12112Orientation.signs 10 0x8690907191838673706393629062863276326032))).map Grid.toRows)
private def box12112_21_gram860_run0 : Option (Grid 12) := box12112_21_gram860_run0Rows.map Grid.ofRows
private theorem box12112_21_gram860_run0_eq : (box12112_21_gram859_left.bind (run row12112Orientation.signs 10 0x8690907191838673706393629062863276326032)) = box12112_21_gram860_run0 := by decide +kernel

private theorem box12112_21_gram860_run : box12112_21_gram859_left.bind (run row12112Orientation.signs 10 0x8690907191838673706393629062863276326032) = box12112_21_gram860_run0 :=
  box12112_21_gram860_run0_eq

private def box12112_21_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram860_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram860_left : Option (Grid 12) := box12112_21_gram860_leftRows.map Grid.ofRows
private theorem box12112_21_gram860_left_eq : splitChild? row12112Orientation.signs box12112_21_gram860_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram860_left := by decide +kernel

private def box12112_21_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram860_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram860_right : Option (Grid 12) := box12112_21_gram860_rightRows.map Grid.ofRows
private theorem box12112_21_gram860_right_eq : splitChild? row12112Orientation.signs box12112_21_gram860_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram860_right := by decide +kernel

private def box12112_21_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram860_left.bind (run row12112Orientation.signs 9 0x918381929172936292719286728386328132))).map Grid.toRows)
private def box12112_21_gram861_run0 : Option (Grid 12) := box12112_21_gram861_run0Rows.map Grid.ofRows
private theorem box12112_21_gram861_run0_eq : (box12112_21_gram860_left.bind (run row12112Orientation.signs 9 0x918381929172936292719286728386328132)) = box12112_21_gram861_run0 := by decide +kernel

private theorem box12112_21_gram861_run : box12112_21_gram860_left.bind (run row12112Orientation.signs 9 0x918381929172936292719286728386328132) = box12112_21_gram861_run0 :=
  box12112_21_gram861_run0_eq

def box12112_21_gram861 : Tree 12 := .close 9 0x918381929172936292719286728386328132
private theorem box12112_21_gram861_checked : box12112_21_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram860_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram861_run (by decide +kernel)

private def box12112_21_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram860_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_21_gram862_run0 : Option (Grid 12) := box12112_21_gram862_run0Rows.map Grid.ofRows
private theorem box12112_21_gram862_run0_eq : (box12112_21_gram860_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_21_gram862_run0 := by decide +kernel

private theorem box12112_21_gram862_run : box12112_21_gram860_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_21_gram862_run0 :=
  box12112_21_gram862_run0_eq

private def box12112_21_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram862_run0 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram862_left : Option (Grid 12) := box12112_21_gram862_leftRows.map Grid.ofRows
private theorem box12112_21_gram862_left_eq : splitChild? row12112Orientation.signs box12112_21_gram862_run0 0 0 2 3 (95810719567648) false = box12112_21_gram862_left := by decide +kernel

private def box12112_21_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram862_run0 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram862_right : Option (Grid 12) := box12112_21_gram862_rightRows.map Grid.ofRows
private theorem box12112_21_gram862_right_eq : splitChild? row12112Orientation.signs box12112_21_gram862_run0 0 0 2 3 (95810719567648) true = box12112_21_gram862_right := by decide +kernel

private def box12112_21_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram862_left.bind (run row12112Orientation.signs 32 0x986292718641842186906430423042109286718340638453813280324031432186908163806386324391907186907283918370639362906281326132603292712130))).map Grid.toRows)
private def box12112_21_gram863_run0 : Option (Grid 12) := box12112_21_gram863_run0Rows.map Grid.ofRows
private theorem box12112_21_gram863_run0_eq : (box12112_21_gram862_left.bind (run row12112Orientation.signs 32 0x986292718641842186906430423042109286718340638453813280324031432186908163806386324391907186907283918370639362906281326132603292712130)) = box12112_21_gram863_run0 := by decide +kernel

private def box12112_21_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram863_run0.bind (run row12112Orientation.signs 1 0x9862))).map Grid.toRows)
private def box12112_21_gram863_run32 : Option (Grid 12) := box12112_21_gram863_run32Rows.map Grid.ofRows
private theorem box12112_21_gram863_run32_eq : (box12112_21_gram863_run0.bind (run row12112Orientation.signs 1 0x9862)) = box12112_21_gram863_run32 := by decide +kernel

private theorem box12112_21_gram863_run : box12112_21_gram862_left.bind (run row12112Orientation.signs 33 0x986292718641842186906430423042109286718340638453813280324031432186908163806386324391907186907283918370639362906281326132603292712130) = box12112_21_gram863_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x986292718641842186906430423042109286718340638453813280324031432186908163806386324391907186907283918370639362906281326132603292712130 box12112_21_gram863_run0_eq (box12112_21_gram863_run32_eq)

def box12112_21_gram863 : Tree 12 := .close 33 0x986292718641842186906430423042109286718340638453813280324031432186908163806386324391907186907283918370639362906281326132603292712130
private theorem box12112_21_gram863_checked : box12112_21_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram862_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram863_run (by decide +kernel)

private def box12112_21_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram862_right.bind (run row12112Orientation.signs 14 0x81968193918381638692938293628132613292712130928672838632))).map Grid.toRows)
private def box12112_21_gram864_run0 : Option (Grid 12) := box12112_21_gram864_run0Rows.map Grid.ofRows
private theorem box12112_21_gram864_run0_eq : (box12112_21_gram862_right.bind (run row12112Orientation.signs 14 0x81968193918381638692938293628132613292712130928672838632)) = box12112_21_gram864_run0 := by decide +kernel

private theorem box12112_21_gram864_run : box12112_21_gram862_right.bind (run row12112Orientation.signs 14 0x81968193918381638692938293628132613292712130928672838632) = box12112_21_gram864_run0 :=
  box12112_21_gram864_run0_eq

def box12112_21_gram864 : Tree 12 := .close 14 0x81968193918381638692938293628132613292712130928672838632
private theorem box12112_21_gram864_checked : box12112_21_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram862_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram864_run (by decide +kernel)

def box12112_21_gram862 : Tree 12 := .split 1 0x7683 2 3 (95810719567648) box12112_21_gram863 box12112_21_gram864
private theorem box12112_21_gram862_checked : box12112_21_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram860_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram862_run box12112_21_gram862_left_eq box12112_21_gram862_right_eq box12112_21_gram863_checked box12112_21_gram864_checked

def box12112_21_gram860 : Tree 12 := .split 10 0x8690907191838673706393629062863276326032 2 8 (-104969822908417) box12112_21_gram861 box12112_21_gram862
private theorem box12112_21_gram860_checked : box12112_21_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram859_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram860_run box12112_21_gram860_left_eq box12112_21_gram860_right_eq box12112_21_gram861_checked box12112_21_gram862_checked

private def box12112_21_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram859_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_21_gram865_run0 : Option (Grid 12) := box12112_21_gram865_run0Rows.map Grid.ofRows
private theorem box12112_21_gram865_run0_eq : (box12112_21_gram859_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_21_gram865_run0 := by decide +kernel

private theorem box12112_21_gram865_run : box12112_21_gram859_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_21_gram865_run0 :=
  box12112_21_gram865_run0_eq

private def box12112_21_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram865_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram865_left : Option (Grid 12) := box12112_21_gram865_leftRows.map Grid.ofRows
private theorem box12112_21_gram865_left_eq : splitChild? row12112Orientation.signs box12112_21_gram865_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram865_left := by decide +kernel

private def box12112_21_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram865_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram865_right : Option (Grid 12) := box12112_21_gram865_rightRows.map Grid.ofRows
private theorem box12112_21_gram865_right_eq : splitChild? row12112Orientation.signs box12112_21_gram865_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram865_right := by decide +kernel

private def box12112_21_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram865_left.bind (run row12112Orientation.signs 26 0x81638192916292718690978061988096928690868193918370638692938293629062927190719286768372839183718386328132))).map Grid.toRows)
private def box12112_21_gram866_run0 : Option (Grid 12) := box12112_21_gram866_run0Rows.map Grid.ofRows
private theorem box12112_21_gram866_run0_eq : (box12112_21_gram865_left.bind (run row12112Orientation.signs 26 0x81638192916292718690978061988096928690868193918370638692938293629062927190719286768372839183718386328132)) = box12112_21_gram866_run0 := by decide +kernel

private theorem box12112_21_gram866_run : box12112_21_gram865_left.bind (run row12112Orientation.signs 26 0x81638192916292718690978061988096928690868193918370638692938293629062927190719286768372839183718386328132) = box12112_21_gram866_run0 :=
  box12112_21_gram866_run0_eq

def box12112_21_gram866 : Tree 12 := .close 26 0x81638192916292718690978061988096928690868193918370638692938293629062927190719286768372839183718386328132
private theorem box12112_21_gram866_checked : box12112_21_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram865_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram866_run (by decide +kernel)

private theorem box12112_21_gram867_run : box12112_21_gram865_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram865_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram865_right

private def box12112_21_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram865_right 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram867_left : Option (Grid 12) := box12112_21_gram867_leftRows.map Grid.ofRows
private theorem box12112_21_gram867_left_eq : splitChild? row12112Orientation.signs box12112_21_gram865_right 0 0 2 3 (95810719567648) false = box12112_21_gram867_left := by decide +kernel

private def box12112_21_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram865_right 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram867_right : Option (Grid 12) := box12112_21_gram867_rightRows.map Grid.ofRows
private theorem box12112_21_gram867_right_eq : splitChild? row12112Orientation.signs box12112_21_gram865_right 0 0 2 3 (95810719567648) true = box12112_21_gram867_right := by decide +kernel

private def box12112_21_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram867_left.bind (run row12112Orientation.signs 27 0x42b3b26342636482b3724321423042107283b2637263406340314321b376768386324391425186909183936290625132603292712130))).map Grid.toRows)
private def box12112_21_gram868_run0 : Option (Grid 12) := box12112_21_gram868_run0Rows.map Grid.ofRows
private theorem box12112_21_gram868_run0_eq : (box12112_21_gram867_left.bind (run row12112Orientation.signs 27 0x42b3b26342636482b3724321423042107283b2637263406340314321b376768386324391425186909183936290625132603292712130)) = box12112_21_gram868_run0 := by decide +kernel

private theorem box12112_21_gram868_run : box12112_21_gram867_left.bind (run row12112Orientation.signs 27 0x42b3b26342636482b3724321423042107283b2637263406340314321b376768386324391425186909183936290625132603292712130) = box12112_21_gram868_run0 :=
  box12112_21_gram868_run0_eq

def box12112_21_gram868 : Tree 12 := .close 27 0x42b3b26342636482b3724321423042107283b2637263406340314321b376768386324391425186909183936290625132603292712130
private theorem box12112_21_gram868_checked : box12112_21_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram867_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram868_run (by decide +kernel)

private def box12112_21_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram867_right.bind (run row12112Orientation.signs 32 0x964164306194918381634063936264328132613242514031432186904210513260324391907142512130321092869183718370639062863276328132513260322130))).map Grid.toRows)
private def box12112_21_gram869_run0 : Option (Grid 12) := box12112_21_gram869_run0Rows.map Grid.ofRows
private theorem box12112_21_gram869_run0_eq : (box12112_21_gram867_right.bind (run row12112Orientation.signs 32 0x964164306194918381634063936264328132613242514031432186904210513260324391907142512130321092869183718370639062863276328132513260322130)) = box12112_21_gram869_run0 := by decide +kernel

private def box12112_21_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram869_run0.bind (run row12112Orientation.signs 1 0x9641))).map Grid.toRows)
private def box12112_21_gram869_run32 : Option (Grid 12) := box12112_21_gram869_run32Rows.map Grid.ofRows
private theorem box12112_21_gram869_run32_eq : (box12112_21_gram869_run0.bind (run row12112Orientation.signs 1 0x9641)) = box12112_21_gram869_run32 := by decide +kernel

private theorem box12112_21_gram869_run : box12112_21_gram867_right.bind (run row12112Orientation.signs 33 0x964164306194918381634063936264328132613242514031432186904210513260324391907142512130321092869183718370639062863276328132513260322130) = box12112_21_gram869_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x964164306194918381634063936264328132613242514031432186904210513260324391907142512130321092869183718370639062863276328132513260322130 box12112_21_gram869_run0_eq (box12112_21_gram869_run32_eq)

def box12112_21_gram869 : Tree 12 := .close 33 0x964164306194918381634063936264328132613242514031432186904210513260324391907142512130321092869183718370639062863276328132513260322130
private theorem box12112_21_gram869_checked : box12112_21_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram867_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram869_run (by decide +kernel)

def box12112_21_gram867 : Tree 12 := .split 0 0x0 2 3 (95810719567648) box12112_21_gram868 box12112_21_gram869
private theorem box12112_21_gram867_checked : box12112_21_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram865_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram867_run box12112_21_gram867_left_eq box12112_21_gram867_right_eq box12112_21_gram868_checked box12112_21_gram869_checked

def box12112_21_gram865 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-104969822908417) box12112_21_gram866 box12112_21_gram867
private theorem box12112_21_gram865_checked : box12112_21_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram859_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram865_run box12112_21_gram865_left_eq box12112_21_gram865_right_eq box12112_21_gram866_checked box12112_21_gram867_checked

def box12112_21_gram859 : Tree 12 := .split 4 0x9271728386328132 3 6 (29869923550216) box12112_21_gram860 box12112_21_gram865
private theorem box12112_21_gram859_checked : box12112_21_gram859.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram858_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram859_run box12112_21_gram859_left_eq box12112_21_gram859_right_eq box12112_21_gram860_checked box12112_21_gram865_checked

private def box12112_21_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram858_right.bind (run row12112Orientation.signs 4 0x9021428586528032))).map Grid.toRows)
private def box12112_21_gram870_run0 : Option (Grid 12) := box12112_21_gram870_run0Rows.map Grid.ofRows
private theorem box12112_21_gram870_run0_eq : (box12112_21_gram858_right.bind (run row12112Orientation.signs 4 0x9021428586528032)) = box12112_21_gram870_run0 := by decide +kernel

private theorem box12112_21_gram870_run : box12112_21_gram858_right.bind (run row12112Orientation.signs 4 0x9021428586528032) = box12112_21_gram870_run0 :=
  box12112_21_gram870_run0_eq

private def box12112_21_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram870_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram870_left : Option (Grid 12) := box12112_21_gram870_leftRows.map Grid.ofRows
private theorem box12112_21_gram870_left_eq : splitChild? row12112Orientation.signs box12112_21_gram870_run0 0 0 3 6 (29869923550216) false = box12112_21_gram870_left := by decide +kernel

private def box12112_21_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram870_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram870_right : Option (Grid 12) := box12112_21_gram870_rightRows.map Grid.ofRows
private theorem box12112_21_gram870_right_eq : splitChild? row12112Orientation.signs box12112_21_gram870_run0 0 0 3 6 (29869923550216) true = box12112_21_gram870_right := by decide +kernel

private def box12112_21_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram870_left.bind (run row12112Orientation.signs 11 0x72637683869090717063768391639362906261326032))).map Grid.toRows)
private def box12112_21_gram871_run0 : Option (Grid 12) := box12112_21_gram871_run0Rows.map Grid.ofRows
private theorem box12112_21_gram871_run0_eq : (box12112_21_gram870_left.bind (run row12112Orientation.signs 11 0x72637683869090717063768391639362906261326032)) = box12112_21_gram871_run0 := by decide +kernel

private theorem box12112_21_gram871_run : box12112_21_gram870_left.bind (run row12112Orientation.signs 11 0x72637683869090717063768391639362906261326032) = box12112_21_gram871_run0 :=
  box12112_21_gram871_run0_eq

private def box12112_21_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram871_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram871_left : Option (Grid 12) := box12112_21_gram871_leftRows.map Grid.ofRows
private theorem box12112_21_gram871_left_eq : splitChild? row12112Orientation.signs box12112_21_gram871_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram871_left := by decide +kernel

private def box12112_21_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram871_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram871_right : Option (Grid 12) := box12112_21_gram871_rightRows.map Grid.ofRows
private theorem box12112_21_gram871_right_eq : splitChild? row12112Orientation.signs box12112_21_gram871_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram871_right := by decide +kernel

private def box12112_21_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram871_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b1627283b2637280))).map Grid.toRows)
private def box12112_21_gram872_run0 : Option (Grid 12) := box12112_21_gram872_run0Rows.map Grid.ofRows
private theorem box12112_21_gram872_run0_eq : (box12112_21_gram871_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b1627283b2637280)) = box12112_21_gram872_run0 := by decide +kernel

private theorem box12112_21_gram872_run : box12112_21_gram871_left.bind (run row12112Orientation.signs 8 0xb263b372b263b372b1627283b2637280) = box12112_21_gram872_run0 :=
  box12112_21_gram872_run0_eq

private def box12112_21_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram872_run0 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram872_left : Option (Grid 12) := box12112_21_gram872_leftRows.map Grid.ofRows
private theorem box12112_21_gram872_left_eq : splitChild? row12112Orientation.signs box12112_21_gram872_run0 0 0 2 3 (95810719567648) false = box12112_21_gram872_left := by decide +kernel

private def box12112_21_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram872_run0 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram872_right : Option (Grid 12) := box12112_21_gram872_rightRows.map Grid.ofRows
private theorem box12112_21_gram872_right_eq : splitChild? row12112Orientation.signs box12112_21_gram872_run0 0 0 2 3 (95810719567648) true = box12112_21_gram872_right := by decide +kernel

private def box12112_21_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram872_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130))).map Grid.toRows)
private def box12112_21_gram873_run0 : Option (Grid 12) := box12112_21_gram873_run0Rows.map Grid.ofRows
private theorem box12112_21_gram873_run0_eq : (box12112_21_gram872_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130)) = box12112_21_gram873_run0 := by decide +kernel

private theorem box12112_21_gram873_run : box12112_21_gram872_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130) = box12112_21_gram873_run0 :=
  box12112_21_gram873_run0_eq

def box12112_21_gram873 : Tree 12 := .close 14 0x21b7b1a5a19472837183b5636582538291825182b372863281322130
private theorem box12112_21_gram873_checked : box12112_21_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram872_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram873_run (by decide +kernel)

private def box12112_21_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram872_right.bind (run row12112Orientation.signs 9 0x619464838453538286324321431040212130))).map Grid.toRows)
private def box12112_21_gram874_run0 : Option (Grid 12) := box12112_21_gram874_run0Rows.map Grid.ofRows
private theorem box12112_21_gram874_run0_eq : (box12112_21_gram872_right.bind (run row12112Orientation.signs 9 0x619464838453538286324321431040212130)) = box12112_21_gram874_run0 := by decide +kernel

private theorem box12112_21_gram874_run : box12112_21_gram872_right.bind (run row12112Orientation.signs 9 0x619464838453538286324321431040212130) = box12112_21_gram874_run0 :=
  box12112_21_gram874_run0_eq

def box12112_21_gram874 : Tree 12 := .close 9 0x619464838453538286324321431040212130
private theorem box12112_21_gram874_checked : box12112_21_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram872_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram874_run (by decide +kernel)

def box12112_21_gram872 : Tree 12 := .split 8 0xb263b372b263b372b1627283b2637280 2 3 (95810719567648) box12112_21_gram873 box12112_21_gram874
private theorem box12112_21_gram872_checked : box12112_21_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram871_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram872_run box12112_21_gram872_left_eq box12112_21_gram872_right_eq box12112_21_gram873_checked box12112_21_gram874_checked

private def box12112_21_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram871_right.bind (run row12112Orientation.signs 32 0xb142b43242814251843143214310b3875496b1a5a194b863b563b2639182b372b1724021b16095869286b2764285768372837183b06365825382518286328132))).map Grid.toRows)
private def box12112_21_gram875_run0 : Option (Grid 12) := box12112_21_gram875_run0Rows.map Grid.ofRows
private theorem box12112_21_gram875_run0_eq : (box12112_21_gram871_right.bind (run row12112Orientation.signs 32 0xb142b43242814251843143214310b3875496b1a5a194b863b563b2639182b372b1724021b16095869286b2764285768372837183b06365825382518286328132)) = box12112_21_gram875_run0 := by decide +kernel

private theorem box12112_21_gram875_run : box12112_21_gram871_right.bind (run row12112Orientation.signs 32 0xb142b43242814251843143214310b3875496b1a5a194b863b563b2639182b372b1724021b16095869286b2764285768372837183b06365825382518286328132) = box12112_21_gram875_run0 :=
  box12112_21_gram875_run0_eq

def box12112_21_gram875 : Tree 12 := .close 32 0xb142b43242814251843143214310b3875496b1a5a194b863b563b2639182b372b1724021b16095869286b2764285768372837183b06365825382518286328132
private theorem box12112_21_gram875_checked : box12112_21_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram871_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram875_run (by decide +kernel)

def box12112_21_gram871 : Tree 12 := .split 11 0x72637683869090717063768391639362906261326032 2 8 (-82107188418115) box12112_21_gram872 box12112_21_gram875
private theorem box12112_21_gram871_checked : box12112_21_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram870_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram871_run box12112_21_gram871_left_eq box12112_21_gram871_right_eq box12112_21_gram872_checked box12112_21_gram875_checked

private def box12112_21_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram870_right.bind (run row12112Orientation.signs 17 0x8632867376327283728072637683869090629071916370639362b160768361326032))).map Grid.toRows)
private def box12112_21_gram876_run0 : Option (Grid 12) := box12112_21_gram876_run0Rows.map Grid.ofRows
private theorem box12112_21_gram876_run0_eq : (box12112_21_gram870_right.bind (run row12112Orientation.signs 17 0x8632867376327283728072637683869090629071916370639362b160768361326032)) = box12112_21_gram876_run0 := by decide +kernel

private theorem box12112_21_gram876_run : box12112_21_gram870_right.bind (run row12112Orientation.signs 17 0x8632867376327283728072637683869090629071916370639362b160768361326032) = box12112_21_gram876_run0 :=
  box12112_21_gram876_run0_eq

private def box12112_21_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram876_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram876_left : Option (Grid 12) := box12112_21_gram876_leftRows.map Grid.ofRows
private theorem box12112_21_gram876_left_eq : splitChild? row12112Orientation.signs box12112_21_gram876_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram876_left := by decide +kernel

private def box12112_21_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram876_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram876_right : Option (Grid 12) := box12112_21_gram876_rightRows.map Grid.ofRows
private theorem box12112_21_gram876_right_eq : splitChild? row12112Orientation.signs box12112_21_gram876_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram876_right := by decide +kernel

private def box12112_21_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram876_left.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2636582))).map Grid.toRows)
private def box12112_21_gram877_run0 : Option (Grid 12) := box12112_21_gram877_run0Rows.map Grid.ofRows
private theorem box12112_21_gram877_run0_eq : (box12112_21_gram876_left.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2636582)) = box12112_21_gram877_run0 := by decide +kernel

private theorem box12112_21_gram877_run : box12112_21_gram876_left.bind (run row12112Orientation.signs 7 0xb263b372b263b3727283b2636582) = box12112_21_gram877_run0 :=
  box12112_21_gram877_run0_eq

private def box12112_21_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram877_run0 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram877_left : Option (Grid 12) := box12112_21_gram877_leftRows.map Grid.ofRows
private theorem box12112_21_gram877_left_eq : splitChild? row12112Orientation.signs box12112_21_gram877_run0 0 0 2 3 (95810719567648) false = box12112_21_gram877_left := by decide +kernel

private def box12112_21_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram877_run0 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram877_right : Option (Grid 12) := box12112_21_gram877_rightRows.map Grid.ofRows
private theorem box12112_21_gram877_right_eq : splitChild? row12112Orientation.signs box12112_21_gram877_run0 0 0 2 3 (95810719567648) true = box12112_21_gram877_right := by decide +kernel

private def box12112_21_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram877_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182b37286328132))).map Grid.toRows)
private def box12112_21_gram878_run0 : Option (Grid 12) := box12112_21_gram878_run0Rows.map Grid.ofRows
private theorem box12112_21_gram878_run0_eq : (box12112_21_gram877_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182b37286328132)) = box12112_21_gram878_run0 := by decide +kernel

private theorem box12112_21_gram878_run : box12112_21_gram877_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b5636582538291825182b37286328132) = box12112_21_gram878_run0 :=
  box12112_21_gram878_run0_eq

def box12112_21_gram878 : Tree 12 := .close 13 0x21b7b1a5a19472837183b5636582538291825182b37286328132
private theorem box12112_21_gram878_checked : box12112_21_gram878.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram877_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram878_run (by decide +kernel)

private def box12112_21_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram877_right.bind (run row12112Orientation.signs 32 0x905454b3b563b372b432956154614251432143104210321051bab1a5a19472839183b563b26353825182b372b172936265328132713261325132927140212130))).map Grid.toRows)
private def box12112_21_gram879_run0 : Option (Grid 12) := box12112_21_gram879_run0Rows.map Grid.ofRows
private theorem box12112_21_gram879_run0_eq : (box12112_21_gram877_right.bind (run row12112Orientation.signs 32 0x905454b3b563b372b432956154614251432143104210321051bab1a5a19472839183b563b26353825182b372b172936265328132713261325132927140212130)) = box12112_21_gram879_run0 := by decide +kernel

private theorem box12112_21_gram879_run : box12112_21_gram877_right.bind (run row12112Orientation.signs 32 0x905454b3b563b372b432956154614251432143104210321051bab1a5a19472839183b563b26353825182b372b172936265328132713261325132927140212130) = box12112_21_gram879_run0 :=
  box12112_21_gram879_run0_eq

def box12112_21_gram879 : Tree 12 := .close 32 0x905454b3b563b372b432956154614251432143104210321051bab1a5a19472839183b563b26353825182b372b172936265328132713261325132927140212130
private theorem box12112_21_gram879_checked : box12112_21_gram879.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram877_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram879_run (by decide +kernel)

def box12112_21_gram877 : Tree 12 := .split 7 0xb263b372b263b3727283b2636582 2 3 (95810719567648) box12112_21_gram878 box12112_21_gram879
private theorem box12112_21_gram877_checked : box12112_21_gram877.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram876_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram877_run box12112_21_gram877_left_eq box12112_21_gram877_right_eq box12112_21_gram878_checked box12112_21_gram879_checked

private def box12112_21_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram876_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586846580636582518286328132))).map Grid.toRows)
private def box12112_21_gram880_run0 : Option (Grid 12) := box12112_21_gram880_run0Rows.map Grid.ofRows
private theorem box12112_21_gram880_run0_eq : (box12112_21_gram876_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586846580636582518286328132)) = box12112_21_gram880_run0 := by decide +kernel

private theorem box12112_21_gram880_run : box12112_21_gram876_right.bind (run row12112Orientation.signs 13 0x8142428184614251648054969586846580636582518286328132) = box12112_21_gram880_run0 :=
  box12112_21_gram880_run0_eq

def box12112_21_gram880 : Tree 12 := .close 13 0x8142428184614251648054969586846580636582518286328132
private theorem box12112_21_gram880_checked : box12112_21_gram880.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram876_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram880_run (by decide +kernel)

def box12112_21_gram876 : Tree 12 := .split 17 0x8632867376327283728072637683869090629071916370639362b160768361326032 2 8 (-82107188418115) box12112_21_gram877 box12112_21_gram880
private theorem box12112_21_gram876_checked : box12112_21_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram870_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram876_run box12112_21_gram876_left_eq box12112_21_gram876_right_eq box12112_21_gram877_checked box12112_21_gram880_checked

def box12112_21_gram870 : Tree 12 := .split 4 0x9021428586528032 3 6 (29869923550216) box12112_21_gram871 box12112_21_gram876
private theorem box12112_21_gram870_checked : box12112_21_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram858_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram870_run box12112_21_gram870_left_eq box12112_21_gram870_right_eq box12112_21_gram871_checked box12112_21_gram876_checked

def box12112_21_gram858 : Tree 12 := .split 1 0x9271 2 8 (-93538505663266) box12112_21_gram859 box12112_21_gram870
private theorem box12112_21_gram858_checked : box12112_21_gram858.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram857_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram858_run box12112_21_gram858_left_eq box12112_21_gram858_right_eq box12112_21_gram859_checked box12112_21_gram870_checked

private def box12112_21_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram857_right.bind (run row12112Orientation.signs 7 0x916393629271b1607683b0636132))).map Grid.toRows)
private def box12112_21_gram881_run0 : Option (Grid 12) := box12112_21_gram881_run0Rows.map Grid.ofRows
private theorem box12112_21_gram881_run0_eq : (box12112_21_gram857_right.bind (run row12112Orientation.signs 7 0x916393629271b1607683b0636132)) = box12112_21_gram881_run0 := by decide +kernel

private theorem box12112_21_gram881_run : box12112_21_gram857_right.bind (run row12112Orientation.signs 7 0x916393629271b1607683b0636132) = box12112_21_gram881_run0 :=
  box12112_21_gram881_run0_eq

private def box12112_21_gram881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram881_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram881_left : Option (Grid 12) := box12112_21_gram881_leftRows.map Grid.ofRows
private theorem box12112_21_gram881_left_eq : splitChild? row12112Orientation.signs box12112_21_gram881_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram881_left := by decide +kernel

private def box12112_21_gram881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram881_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram881_right : Option (Grid 12) := box12112_21_gram881_rightRows.map Grid.ofRows
private theorem box12112_21_gram881_right_eq : splitChild? row12112Orientation.signs box12112_21_gram881_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram881_right := by decide +kernel

private def box12112_21_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram881_left.bind (run row12112Orientation.signs 2 0x92717283))).map Grid.toRows)
private def box12112_21_gram882_run0 : Option (Grid 12) := box12112_21_gram882_run0Rows.map Grid.ofRows
private theorem box12112_21_gram882_run0_eq : (box12112_21_gram881_left.bind (run row12112Orientation.signs 2 0x92717283)) = box12112_21_gram882_run0 := by decide +kernel

private theorem box12112_21_gram882_run : box12112_21_gram881_left.bind (run row12112Orientation.signs 2 0x92717283) = box12112_21_gram882_run0 :=
  box12112_21_gram882_run0_eq

private def box12112_21_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram882_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram882_left : Option (Grid 12) := box12112_21_gram882_leftRows.map Grid.ofRows
private theorem box12112_21_gram882_left_eq : splitChild? row12112Orientation.signs box12112_21_gram882_run0 0 0 3 6 (53600824158824) false = box12112_21_gram882_left := by decide +kernel

private def box12112_21_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram882_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram882_right : Option (Grid 12) := box12112_21_gram882_rightRows.map Grid.ofRows
private theorem box12112_21_gram882_right_eq : splitChild? row12112Orientation.signs box12112_21_gram882_run0 0 0 3 6 (53600824158824) true = box12112_21_gram882_right := by decide +kernel

private def box12112_21_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram882_left.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_21_gram883_run0 : Option (Grid 12) := box12112_21_gram883_run0Rows.map Grid.ofRows
private theorem box12112_21_gram883_run0_eq : (box12112_21_gram882_left.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_21_gram883_run0 := by decide +kernel

private theorem box12112_21_gram883_run : box12112_21_gram882_left.bind (run row12112Orientation.signs 2 0x93626132) = box12112_21_gram883_run0 :=
  box12112_21_gram883_run0_eq

private def box12112_21_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram883_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram883_left : Option (Grid 12) := box12112_21_gram883_leftRows.map Grid.ofRows
private theorem box12112_21_gram883_left_eq : splitChild? row12112Orientation.signs box12112_21_gram883_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram883_left := by decide +kernel

private def box12112_21_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram883_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram883_right : Option (Grid 12) := box12112_21_gram883_rightRows.map Grid.ofRows
private theorem box12112_21_gram883_right_eq : splitChild? row12112Orientation.signs box12112_21_gram883_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram883_right := by decide +kernel

private def box12112_21_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram883_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_21_gram884_run0 : Option (Grid 12) := box12112_21_gram884_run0Rows.map Grid.ofRows
private theorem box12112_21_gram884_run0_eq : (box12112_21_gram883_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_21_gram884_run0 := by decide +kernel

private theorem box12112_21_gram884_run : box12112_21_gram883_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_21_gram884_run0 :=
  box12112_21_gram884_run0_eq

def box12112_21_gram884 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_21_gram884_checked : box12112_21_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram884_run (by decide +kernel)

private theorem box12112_21_gram885_run : box12112_21_gram883_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram883_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram883_right

private def box12112_21_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram883_right 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram885_left : Option (Grid 12) := box12112_21_gram885_leftRows.map Grid.ofRows
private theorem box12112_21_gram885_left_eq : splitChild? row12112Orientation.signs box12112_21_gram883_right 0 0 2 3 (95810719567648) false = box12112_21_gram885_left := by decide +kernel

private def box12112_21_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram883_right 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram885_right : Option (Grid 12) := box12112_21_gram885_rightRows.map Grid.ofRows
private theorem box12112_21_gram885_right_eq : splitChild? row12112Orientation.signs box12112_21_gram883_right 0 0 2 3 (95810719567648) true = box12112_21_gram885_right := by decide +kernel

private def box12112_21_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram885_left.bind (run row12112Orientation.signs 8 0x61946430403143214391916261322130))).map Grid.toRows)
private def box12112_21_gram886_run0 : Option (Grid 12) := box12112_21_gram886_run0Rows.map Grid.ofRows
private theorem box12112_21_gram886_run0_eq : (box12112_21_gram885_left.bind (run row12112Orientation.signs 8 0x61946430403143214391916261322130)) = box12112_21_gram886_run0 := by decide +kernel

private theorem box12112_21_gram886_run : box12112_21_gram885_left.bind (run row12112Orientation.signs 8 0x61946430403143214391916261322130) = box12112_21_gram886_run0 :=
  box12112_21_gram886_run0_eq

def box12112_21_gram886 : Tree 12 := .close 8 0x61946430403143214391916261322130
private theorem box12112_21_gram886_checked : box12112_21_gram886.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram885_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram886_run (by decide +kernel)

private def box12112_21_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram885_right.bind (run row12112Orientation.signs 14 0x91646430431040634031432142106032439191834253813261322130))).map Grid.toRows)
private def box12112_21_gram887_run0 : Option (Grid 12) := box12112_21_gram887_run0Rows.map Grid.ofRows
private theorem box12112_21_gram887_run0_eq : (box12112_21_gram885_right.bind (run row12112Orientation.signs 14 0x91646430431040634031432142106032439191834253813261322130)) = box12112_21_gram887_run0 := by decide +kernel

private theorem box12112_21_gram887_run : box12112_21_gram885_right.bind (run row12112Orientation.signs 14 0x91646430431040634031432142106032439191834253813261322130) = box12112_21_gram887_run0 :=
  box12112_21_gram887_run0_eq

def box12112_21_gram887 : Tree 12 := .close 14 0x91646430431040634031432142106032439191834253813261322130
private theorem box12112_21_gram887_checked : box12112_21_gram887.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram885_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram887_run (by decide +kernel)

def box12112_21_gram885 : Tree 12 := .split 0 0x0 2 3 (95810719567648) box12112_21_gram886 box12112_21_gram887
private theorem box12112_21_gram885_checked : box12112_21_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram883_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram885_run box12112_21_gram885_left_eq box12112_21_gram885_right_eq box12112_21_gram886_checked box12112_21_gram887_checked

def box12112_21_gram883 : Tree 12 := .split 2 0x93626132 2 8 (-104969822908417) box12112_21_gram884 box12112_21_gram885
private theorem box12112_21_gram883_checked : box12112_21_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram882_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram883_run box12112_21_gram883_left_eq box12112_21_gram883_right_eq box12112_21_gram884_checked box12112_21_gram885_checked

private def box12112_21_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram882_right.bind (run row12112Orientation.signs 7 0x4210403143919362916261326032))).map Grid.toRows)
private def box12112_21_gram888_run0 : Option (Grid 12) := box12112_21_gram888_run0Rows.map Grid.ofRows
private theorem box12112_21_gram888_run0_eq : (box12112_21_gram882_right.bind (run row12112Orientation.signs 7 0x4210403143919362916261326032)) = box12112_21_gram888_run0 := by decide +kernel

private theorem box12112_21_gram888_run : box12112_21_gram882_right.bind (run row12112Orientation.signs 7 0x4210403143919362916261326032) = box12112_21_gram888_run0 :=
  box12112_21_gram888_run0_eq

private def box12112_21_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram888_run0 0 0 2 8 (-104969822908417) false).map Grid.toRows)
private def box12112_21_gram888_left : Option (Grid 12) := box12112_21_gram888_leftRows.map Grid.ofRows
private theorem box12112_21_gram888_left_eq : splitChild? row12112Orientation.signs box12112_21_gram888_run0 0 0 2 8 (-104969822908417) false = box12112_21_gram888_left := by decide +kernel

private def box12112_21_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram888_run0 0 0 2 8 (-104969822908417) true).map Grid.toRows)
private def box12112_21_gram888_right : Option (Grid 12) := box12112_21_gram888_rightRows.map Grid.ofRows
private theorem box12112_21_gram888_right_eq : splitChild? row12112Orientation.signs box12112_21_gram888_run0 0 0 2 8 (-104969822908417) true = box12112_21_gram888_right := by decide +kernel

private def box12112_21_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram888_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132))).map Grid.toRows)
private def box12112_21_gram889_run0 : Option (Grid 12) := box12112_21_gram889_run0Rows.map Grid.ofRows
private theorem box12112_21_gram889_run0_eq : (box12112_21_gram888_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132)) = box12112_21_gram889_run0 := by decide +kernel

private theorem box12112_21_gram889_run : box12112_21_gram888_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132) = box12112_21_gram889_run0 :=
  box12112_21_gram889_run0_eq

def box12112_21_gram889 : Tree 12 := .close 8 0x61946430406340314321439191838132
private theorem box12112_21_gram889_checked : box12112_21_gram889.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram888_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram889_run (by decide +kernel)

private theorem box12112_21_gram890_run : box12112_21_gram888_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram888_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram888_right

private def box12112_21_gram890_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram888_right 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram890_left : Option (Grid 12) := box12112_21_gram890_leftRows.map Grid.ofRows
private theorem box12112_21_gram890_left_eq : splitChild? row12112Orientation.signs box12112_21_gram888_right 0 0 2 3 (95810719567648) false = box12112_21_gram890_left := by decide +kernel

private def box12112_21_gram890_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram888_right 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram890_right : Option (Grid 12) := box12112_21_gram890_rightRows.map Grid.ofRows
private theorem box12112_21_gram890_right_eq : splitChild? row12112Orientation.signs box12112_21_gram888_right 0 0 2 3 (95810719567648) true = box12112_21_gram890_right := by decide +kernel

private def box12112_21_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram890_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132))).map Grid.toRows)
private def box12112_21_gram891_run0 : Option (Grid 12) := box12112_21_gram891_run0Rows.map Grid.ofRows
private theorem box12112_21_gram891_run0_eq : (box12112_21_gram890_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132)) = box12112_21_gram891_run0 := by decide +kernel

private theorem box12112_21_gram891_run : box12112_21_gram890_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132) = box12112_21_gram891_run0 :=
  box12112_21_gram891_run0_eq

def box12112_21_gram891 : Tree 12 := .close 7 0x6194643040314321439191626132
private theorem box12112_21_gram891_checked : box12112_21_gram891.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram890_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram891_run (by decide +kernel)

private def box12112_21_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram890_right.bind (run row12112Orientation.signs 23 0x91646432426143216430423042103210619440636432613260324031432121304210321042512130321051322130))).map Grid.toRows)
private def box12112_21_gram892_run0 : Option (Grid 12) := box12112_21_gram892_run0Rows.map Grid.ofRows
private theorem box12112_21_gram892_run0_eq : (box12112_21_gram890_right.bind (run row12112Orientation.signs 23 0x91646432426143216430423042103210619440636432613260324031432121304210321042512130321051322130)) = box12112_21_gram892_run0 := by decide +kernel

private theorem box12112_21_gram892_run : box12112_21_gram890_right.bind (run row12112Orientation.signs 23 0x91646432426143216430423042103210619440636432613260324031432121304210321042512130321051322130) = box12112_21_gram892_run0 :=
  box12112_21_gram892_run0_eq

def box12112_21_gram892 : Tree 12 := .close 23 0x91646432426143216430423042103210619440636432613260324031432121304210321042512130321051322130
private theorem box12112_21_gram892_checked : box12112_21_gram892.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram890_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram892_run (by decide +kernel)

def box12112_21_gram890 : Tree 12 := .split 0 0x0 2 3 (95810719567648) box12112_21_gram891 box12112_21_gram892
private theorem box12112_21_gram890_checked : box12112_21_gram890.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram888_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram890_run box12112_21_gram890_left_eq box12112_21_gram890_right_eq box12112_21_gram891_checked box12112_21_gram892_checked

def box12112_21_gram888 : Tree 12 := .split 7 0x4210403143919362916261326032 2 8 (-104969822908417) box12112_21_gram889 box12112_21_gram890
private theorem box12112_21_gram888_checked : box12112_21_gram888.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram882_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram888_run box12112_21_gram888_left_eq box12112_21_gram888_right_eq box12112_21_gram889_checked box12112_21_gram890_checked

def box12112_21_gram882 : Tree 12 := .split 2 0x92717283 3 6 (53600824158824) box12112_21_gram883 box12112_21_gram888
private theorem box12112_21_gram882_checked : box12112_21_gram882.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram881_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram882_run box12112_21_gram882_left_eq box12112_21_gram882_right_eq box12112_21_gram883_checked box12112_21_gram888_checked

private def box12112_21_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram881_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_21_gram893_run0 : Option (Grid 12) := box12112_21_gram893_run0Rows.map Grid.ofRows
private theorem box12112_21_gram893_run0_eq : (box12112_21_gram881_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_21_gram893_run0 := by decide +kernel

private theorem box12112_21_gram893_run : box12112_21_gram881_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_21_gram893_run0 :=
  box12112_21_gram893_run0_eq

private def box12112_21_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram893_run0 0 0 3 6 (53600824158824) false).map Grid.toRows)
private def box12112_21_gram893_left : Option (Grid 12) := box12112_21_gram893_leftRows.map Grid.ofRows
private theorem box12112_21_gram893_left_eq : splitChild? row12112Orientation.signs box12112_21_gram893_run0 0 0 3 6 (53600824158824) false = box12112_21_gram893_left := by decide +kernel

private def box12112_21_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram893_run0 0 0 3 6 (53600824158824) true).map Grid.toRows)
private def box12112_21_gram893_right : Option (Grid 12) := box12112_21_gram893_rightRows.map Grid.ofRows
private theorem box12112_21_gram893_right_eq : splitChild? row12112Orientation.signs box12112_21_gram893_run0 0 0 3 6 (53600824158824) true = box12112_21_gram893_right := by decide +kernel

private def box12112_21_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram893_left.bind (run row12112Orientation.signs 9 0x928686328673763272837280706376836032))).map Grid.toRows)
private def box12112_21_gram894_run0 : Option (Grid 12) := box12112_21_gram894_run0Rows.map Grid.ofRows
private theorem box12112_21_gram894_run0_eq : (box12112_21_gram893_left.bind (run row12112Orientation.signs 9 0x928686328673763272837280706376836032)) = box12112_21_gram894_run0 := by decide +kernel

private theorem box12112_21_gram894_run : box12112_21_gram893_left.bind (run row12112Orientation.signs 9 0x928686328673763272837280706376836032) = box12112_21_gram894_run0 :=
  box12112_21_gram894_run0_eq

private def box12112_21_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram894_run0 0 0 2 8 (-82107188418115) false).map Grid.toRows)
private def box12112_21_gram894_left : Option (Grid 12) := box12112_21_gram894_leftRows.map Grid.ofRows
private theorem box12112_21_gram894_left_eq : splitChild? row12112Orientation.signs box12112_21_gram894_run0 0 0 2 8 (-82107188418115) false = box12112_21_gram894_left := by decide +kernel

private def box12112_21_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram894_run0 0 0 2 8 (-82107188418115) true).map Grid.toRows)
private def box12112_21_gram894_right : Option (Grid 12) := box12112_21_gram894_rightRows.map Grid.ofRows
private theorem box12112_21_gram894_right_eq : splitChild? row12112Orientation.signs box12112_21_gram894_run0 0 0 2 8 (-82107188418115) true = box12112_21_gram894_right := by decide +kernel

private def box12112_21_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram894_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637283))).map Grid.toRows)
private def box12112_21_gram895_run0 : Option (Grid 12) := box12112_21_gram895_run0Rows.map Grid.ofRows
private theorem box12112_21_gram895_run0_eq : (box12112_21_gram894_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637283)) = box12112_21_gram895_run0 := by decide +kernel

private theorem box12112_21_gram895_run : box12112_21_gram894_left.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637283) = box12112_21_gram895_run0 :=
  box12112_21_gram895_run0_eq

private def box12112_21_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram895_run0 0 0 2 3 (95810719567648) false).map Grid.toRows)
private def box12112_21_gram895_left : Option (Grid 12) := box12112_21_gram895_leftRows.map Grid.ofRows
private theorem box12112_21_gram895_left_eq : splitChild? row12112Orientation.signs box12112_21_gram895_run0 0 0 2 3 (95810719567648) false = box12112_21_gram895_left := by decide +kernel

private def box12112_21_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram895_run0 0 0 2 3 (95810719567648) true).map Grid.toRows)
private def box12112_21_gram895_right : Option (Grid 12) := box12112_21_gram895_rightRows.map Grid.ofRows
private theorem box12112_21_gram895_right_eq : splitChild? row12112Orientation.signs box12112_21_gram895_run0 0 0 2 3 (95810719567648) true = box12112_21_gram895_right := by decide +kernel

private def box12112_21_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram895_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563658253825182b172916286328132713261322130))).map Grid.toRows)
private def box12112_21_gram896_run0 : Option (Grid 12) := box12112_21_gram896_run0Rows.map Grid.ofRows
private theorem box12112_21_gram896_run0_eq : (box12112_21_gram895_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563658253825182b172916286328132713261322130)) = box12112_21_gram896_run0 := by decide +kernel

private theorem box12112_21_gram896_run : box12112_21_gram895_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563658253825182b172916286328132713261322130) = box12112_21_gram896_run0 :=
  box12112_21_gram896_run0_eq

def box12112_21_gram896 : Tree 12 := .close 13 0xb1a5a194b563658253825182b172916286328132713261322130
private theorem box12112_21_gram896_checked : box12112_21_gram896.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram895_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram896_run (by decide +kernel)

private def box12112_21_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram895_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b263658253825182b372916281326132513292712130))).map Grid.toRows)
private def box12112_21_gram897_run0 : Option (Grid 12) := box12112_21_gram897_run0Rows.map Grid.ofRows
private theorem box12112_21_gram897_run0_eq : (box12112_21_gram895_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b263658253825182b372916281326132513292712130)) = box12112_21_gram897_run0 := by decide +kernel

private theorem box12112_21_gram897_run : box12112_21_gram895_right.bind (run row12112Orientation.signs 17 0x21b7b1a5a19472837183b563b263658253825182b372916281326132513292712130) = box12112_21_gram897_run0 :=
  box12112_21_gram897_run0_eq

def box12112_21_gram897 : Tree 12 := .close 17 0x21b7b1a5a19472837183b563b263658253825182b372916281326132513292712130
private theorem box12112_21_gram897_checked : box12112_21_gram897.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram895_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram897_run (by decide +kernel)

def box12112_21_gram895 : Tree 12 := .split 6 0xb263b372b263b372b2637283 2 3 (95810719567648) box12112_21_gram896 box12112_21_gram897
private theorem box12112_21_gram895_checked : box12112_21_gram895.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram894_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram895_run box12112_21_gram895_left_eq box12112_21_gram895_right_eq box12112_21_gram896_checked box12112_21_gram897_checked

private def box12112_21_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram894_right.bind (run row12112Orientation.signs 13 0x4281846142515496958642858465618381636582618286328132))).map Grid.toRows)
private def box12112_21_gram898_run0 : Option (Grid 12) := box12112_21_gram898_run0Rows.map Grid.ofRows
private theorem box12112_21_gram898_run0_eq : (box12112_21_gram894_right.bind (run row12112Orientation.signs 13 0x4281846142515496958642858465618381636582618286328132)) = box12112_21_gram898_run0 := by decide +kernel

private theorem box12112_21_gram898_run : box12112_21_gram894_right.bind (run row12112Orientation.signs 13 0x4281846142515496958642858465618381636582618286328132) = box12112_21_gram898_run0 :=
  box12112_21_gram898_run0_eq

def box12112_21_gram898 : Tree 12 := .close 13 0x4281846142515496958642858465618381636582618286328132
private theorem box12112_21_gram898_checked : box12112_21_gram898.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram894_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram898_run (by decide +kernel)

def box12112_21_gram894 : Tree 12 := .split 9 0x928686328673763272837280706376836032 2 8 (-82107188418115) box12112_21_gram895 box12112_21_gram898
private theorem box12112_21_gram894_checked : box12112_21_gram894.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram893_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram894_run box12112_21_gram894_left_eq box12112_21_gram894_right_eq box12112_21_gram895_checked box12112_21_gram898_checked

private def box12112_21_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram893_right.bind (run row12112Orientation.signs 32 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b3729162439142109286b263b3729362863281329271403186738173b263b3727632713243917283726393629162927172807683b263726381637063916261326032))).map Grid.toRows)
private def box12112_21_gram899_run0 : Option (Grid 12) := box12112_21_gram899_run0Rows.map Grid.ofRows
private theorem box12112_21_gram899_run0_eq : (box12112_21_gram893_right.bind (run row12112Orientation.signs 32 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b3729162439142109286b263b3729362863281329271403186738173b263b3727632713243917283726393629162927172807683b263726381637063916261326032)) = box12112_21_gram899_run0 := by decide +kernel

private def box12112_21_gram899_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram899_run0.bind (run row12112Orientation.signs 16 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b372))).map Grid.toRows)
private def box12112_21_gram899_run32 : Option (Grid 12) := box12112_21_gram899_run32Rows.map Grid.ofRows
private theorem box12112_21_gram899_run32_eq : (box12112_21_gram899_run0.bind (run row12112Orientation.signs 16 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b372)) = box12112_21_gram899_run32 := by decide +kernel

private theorem box12112_21_gram899_run : box12112_21_gram893_right.bind (run row12112Orientation.signs 48 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b3729162439142109286b263b3729362863281329271403186738173b263b3727632713243917283726393629162927172807683b263726381637063916261326032) = box12112_21_gram899_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b3729162439142109286b263b3729362863281329271403186738173b263b3727632713243917283726393629162927172807683b263726381637063916261326032 box12112_21_gram899_run0_eq (box12112_21_gram899_run32_eq)

def box12112_21_gram899 : Tree 12 := .close 48 0x42b3b463426343b2b372b4326432428184314321421043914031b26343b2b3729162439142109286b263b3729362863281329271403186738173b263b3727632713243917283726393629162927172807683b263726381637063916261326032
private theorem box12112_21_gram899_checked : box12112_21_gram899.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram893_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram899_run (by decide +kernel)

def box12112_21_gram893 : Tree 12 := .split 1 0x4285 3 6 (53600824158824) box12112_21_gram894 box12112_21_gram899
private theorem box12112_21_gram893_checked : box12112_21_gram893.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram881_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram893_run box12112_21_gram893_left_eq box12112_21_gram893_right_eq box12112_21_gram894_checked box12112_21_gram899_checked

def box12112_21_gram881 : Tree 12 := .split 7 0x916393629271b1607683b0636132 2 8 (-93538505663266) box12112_21_gram882 box12112_21_gram893
private theorem box12112_21_gram881_checked : box12112_21_gram881.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram857_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram881_run box12112_21_gram881_left_eq box12112_21_gram881_right_eq box12112_21_gram882_checked box12112_21_gram893_checked

def box12112_21_gram857 : Tree 12 := .split 1 0x7283 3 6 (41735373854520) box12112_21_gram858 box12112_21_gram881
private theorem box12112_21_gram857_checked : box12112_21_gram857.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram856_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram857_run box12112_21_gram857_left_eq box12112_21_gram857_right_eq box12112_21_gram858_checked box12112_21_gram881_checked

private def box12112_21_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram856_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132))).map Grid.toRows)
private def box12112_21_gram900_run0 : Option (Grid 12) := box12112_21_gram900_run0Rows.map Grid.ofRows
private theorem box12112_21_gram900_run0_eq : (box12112_21_gram856_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132)) = box12112_21_gram900_run0 := by decide +kernel

private theorem box12112_21_gram900_run : box12112_21_gram856_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132) = box12112_21_gram900_run0 :=
  box12112_21_gram900_run0_eq

def box12112_21_gram900 : Tree 12 := .close 9 0x432043854285842142858163618286528132
private theorem box12112_21_gram900_checked : box12112_21_gram900.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram856_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram900_run (by decide +kernel)

def box12112_21_gram856 : Tree 12 := .split 6 0x425151325120506365326032 2 8 (-70675871172964) box12112_21_gram857 box12112_21_gram900
private theorem box12112_21_gram856_checked : box12112_21_gram856.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram855_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram856_run box12112_21_gram856_left_eq box12112_21_gram856_right_eq box12112_21_gram857_checked box12112_21_gram900_checked

private def box12112_21_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram855_right.bind (run row12112Orientation.signs 3 0x867376326132))).map Grid.toRows)
private def box12112_21_gram901_run0 : Option (Grid 12) := box12112_21_gram901_run0Rows.map Grid.ofRows
private theorem box12112_21_gram901_run0_eq : (box12112_21_gram855_right.bind (run row12112Orientation.signs 3 0x867376326132)) = box12112_21_gram901_run0 := by decide +kernel

private theorem box12112_21_gram901_run : box12112_21_gram855_right.bind (run row12112Orientation.signs 3 0x867376326132) = box12112_21_gram901_run0 :=
  box12112_21_gram901_run0_eq

private def box12112_21_gram901_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram901_run0 0 0 2 8 (-70675871172964) false).map Grid.toRows)
private def box12112_21_gram901_left : Option (Grid 12) := box12112_21_gram901_leftRows.map Grid.ofRows
private theorem box12112_21_gram901_left_eq : splitChild? row12112Orientation.signs box12112_21_gram901_run0 0 0 2 8 (-70675871172964) false = box12112_21_gram901_left := by decide +kernel

private def box12112_21_gram901_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram901_run0 0 0 2 8 (-70675871172964) true).map Grid.toRows)
private def box12112_21_gram901_right : Option (Grid 12) := box12112_21_gram901_rightRows.map Grid.ofRows
private theorem box12112_21_gram901_right_eq : splitChild? row12112Orientation.signs box12112_21_gram901_run0 0 0 2 8 (-70675871172964) true = box12112_21_gram901_right := by decide +kernel

private def box12112_21_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram901_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582))).map Grid.toRows)
private def box12112_21_gram902_run0 : Option (Grid 12) := box12112_21_gram902_run0Rows.map Grid.ofRows
private theorem box12112_21_gram902_run0_eq : (box12112_21_gram901_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582)) = box12112_21_gram902_run0 := by decide +kernel

private theorem box12112_21_gram902_run : box12112_21_gram901_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582) = box12112_21_gram902_run0 :=
  box12112_21_gram902_run0_eq

private def box12112_21_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram902_run0 0 0 3 6 (89197175071735) false).map Grid.toRows)
private def box12112_21_gram902_left : Option (Grid 12) := box12112_21_gram902_leftRows.map Grid.ofRows
private theorem box12112_21_gram902_left_eq : splitChild? row12112Orientation.signs box12112_21_gram902_run0 0 0 3 6 (89197175071735) false = box12112_21_gram902_left := by decide +kernel

private def box12112_21_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram902_run0 0 0 3 6 (89197175071735) true).map Grid.toRows)
private def box12112_21_gram902_right : Option (Grid 12) := box12112_21_gram902_rightRows.map Grid.ofRows
private theorem box12112_21_gram902_right_eq : splitChild? row12112Orientation.signs box12112_21_gram902_run0 0 0 3 6 (89197175071735) true = box12112_21_gram902_right := by decide +kernel

private def box12112_21_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram902_left.bind (run row12112Orientation.signs 24 0xb387b860b0634210b3874031b860b0634391b387936291629271726370639162b860b16076839163b063936261326032))).map Grid.toRows)
private def box12112_21_gram903_run0 : Option (Grid 12) := box12112_21_gram903_run0Rows.map Grid.ofRows
private theorem box12112_21_gram903_run0_eq : (box12112_21_gram902_left.bind (run row12112Orientation.signs 24 0xb387b860b0634210b3874031b860b0634391b387936291629271726370639162b860b16076839163b063936261326032)) = box12112_21_gram903_run0 := by decide +kernel

private theorem box12112_21_gram903_run : box12112_21_gram902_left.bind (run row12112Orientation.signs 24 0xb387b860b0634210b3874031b860b0634391b387936291629271726370639162b860b16076839163b063936261326032) = box12112_21_gram903_run0 :=
  box12112_21_gram903_run0_eq

private def box12112_21_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram903_run0 0 0 2 8 (-93538505663266) false).map Grid.toRows)
private def box12112_21_gram903_left : Option (Grid 12) := box12112_21_gram903_leftRows.map Grid.ofRows
private theorem box12112_21_gram903_left_eq : splitChild? row12112Orientation.signs box12112_21_gram903_run0 0 0 2 8 (-93538505663266) false = box12112_21_gram903_left := by decide +kernel

private def box12112_21_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram903_run0 0 0 2 8 (-93538505663266) true).map Grid.toRows)
private def box12112_21_gram903_right : Option (Grid 12) := box12112_21_gram903_rightRows.map Grid.ofRows
private theorem box12112_21_gram903_right_eq : splitChild? row12112Orientation.signs box12112_21_gram903_run0 0 0 2 8 (-93538505663266) true = box12112_21_gram903_right := by decide +kernel

private theorem box12112_21_gram904_run : box12112_21_gram903_left.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram903_left :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram903_left

private def box12112_21_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram903_left 0 0 3 6 (77331724767431) false).map Grid.toRows)
private def box12112_21_gram904_left : Option (Grid 12) := box12112_21_gram904_leftRows.map Grid.ofRows
private theorem box12112_21_gram904_left_eq : splitChild? row12112Orientation.signs box12112_21_gram903_left 0 0 3 6 (77331724767431) false = box12112_21_gram904_left := by decide +kernel

private def box12112_21_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram903_left 0 0 3 6 (77331724767431) true).map Grid.toRows)
private def box12112_21_gram904_right : Option (Grid 12) := box12112_21_gram904_rightRows.map Grid.ofRows
private theorem box12112_21_gram904_right_eq : splitChild? row12112Orientation.signs box12112_21_gram903_left 0 0 3 6 (77331724767431) true = box12112_21_gram904_right := by decide +kernel

private def box12112_21_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram904_left.bind (run row12112Orientation.signs 15 0x619461323261643061944063403143216430423040314321439193626032))).map Grid.toRows)
private def box12112_21_gram905_run0 : Option (Grid 12) := box12112_21_gram905_run0Rows.map Grid.ofRows
private theorem box12112_21_gram905_run0_eq : (box12112_21_gram904_left.bind (run row12112Orientation.signs 15 0x619461323261643061944063403143216430423040314321439193626032)) = box12112_21_gram905_run0 := by decide +kernel

private theorem box12112_21_gram905_run : box12112_21_gram904_left.bind (run row12112Orientation.signs 15 0x619461323261643061944063403143216430423040314321439193626032) = box12112_21_gram905_run0 :=
  box12112_21_gram905_run0_eq

def box12112_21_gram905 : Tree 12 := .close 15 0x619461323261643061944063403143216430423040314321439193626032
private theorem box12112_21_gram905_checked : box12112_21_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram904_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram905_run (by decide +kernel)

private def box12112_21_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram904_right.bind (run row12112Orientation.signs 28 0xb172b142b432b26142616430b1a46194a142b43240314321643042304296b172403143216430423040314321b26372634391a19476839362))).map Grid.toRows)
private def box12112_21_gram906_run0 : Option (Grid 12) := box12112_21_gram906_run0Rows.map Grid.ofRows
private theorem box12112_21_gram906_run0_eq : (box12112_21_gram904_right.bind (run row12112Orientation.signs 28 0xb172b142b432b26142616430b1a46194a142b43240314321643042304296b172403143216430423040314321b26372634391a19476839362)) = box12112_21_gram906_run0 := by decide +kernel

private theorem box12112_21_gram906_run : box12112_21_gram904_right.bind (run row12112Orientation.signs 28 0xb172b142b432b26142616430b1a46194a142b43240314321643042304296b172403143216430423040314321b26372634391a19476839362) = box12112_21_gram906_run0 :=
  box12112_21_gram906_run0_eq

def box12112_21_gram906 : Tree 12 := .close 28 0xb172b142b432b26142616430b1a46194a142b43240314321643042304296b172403143216430423040314321b26372634391a19476839362
private theorem box12112_21_gram906_checked : box12112_21_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram904_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram906_run (by decide +kernel)

def box12112_21_gram904 : Tree 12 := .split 0 0x0 3 6 (77331724767431) box12112_21_gram905 box12112_21_gram906
private theorem box12112_21_gram904_checked : box12112_21_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram903_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram904_run box12112_21_gram904_left_eq box12112_21_gram904_right_eq box12112_21_gram905_checked box12112_21_gram906_checked

private def box12112_21_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram903_right.bind (run row12112Orientation.signs 23 0x31b2b342b142b4324321429642b3b263b372b17271324321643042307283b263b3724031432172804285b2638032))).map Grid.toRows)
private def box12112_21_gram907_run0 : Option (Grid 12) := box12112_21_gram907_run0Rows.map Grid.ofRows
private theorem box12112_21_gram907_run0_eq : (box12112_21_gram903_right.bind (run row12112Orientation.signs 23 0x31b2b342b142b4324321429642b3b263b372b17271324321643042307283b263b3724031432172804285b2638032)) = box12112_21_gram907_run0 := by decide +kernel

private theorem box12112_21_gram907_run : box12112_21_gram903_right.bind (run row12112Orientation.signs 23 0x31b2b342b142b4324321429642b3b263b372b17271324321643042307283b263b3724031432172804285b2638032) = box12112_21_gram907_run0 :=
  box12112_21_gram907_run0_eq

def box12112_21_gram907 : Tree 12 := .close 23 0x31b2b342b142b4324321429642b3b263b372b17271324321643042307283b263b3724031432172804285b2638032
private theorem box12112_21_gram907_checked : box12112_21_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram903_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram907_run (by decide +kernel)

def box12112_21_gram903 : Tree 12 := .split 24 0xb387b860b0634210b3874031b860b0634391b387936291629271726370639162b860b16076839163b063936261326032 2 8 (-93538505663266) box12112_21_gram904 box12112_21_gram907
private theorem box12112_21_gram903_checked : box12112_21_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram902_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram903_run box12112_21_gram903_left_eq box12112_21_gram903_right_eq box12112_21_gram904_checked box12112_21_gram907_checked

private def box12112_21_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram902_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b38742964031432164304230403143214210b863b263439140319362439192717263b120b387a1947683b863b06393629162653261326032))).map Grid.toRows)
private def box12112_21_gram908_run0 : Option (Grid 12) := box12112_21_gram908_run0Rows.map Grid.ofRows
private theorem box12112_21_gram908_run0_eq : (box12112_21_gram902_right.bind (run row12112Orientation.signs 32 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b38742964031432164304230403143214210b863b263439140319362439192717263b120b387a1947683b863b06393629162653261326032)) = box12112_21_gram908_run0 := by decide +kernel

private def box12112_21_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram908_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432))).map Grid.toRows)
private def box12112_21_gram908_run32 : Option (Grid 12) := box12112_21_gram908_run32Rows.map Grid.ofRows
private theorem box12112_21_gram908_run32_eq : (box12112_21_gram908_run0.bind (run row12112Orientation.signs 32 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432)) = box12112_21_gram908_run32 := by decide +kernel

private def box12112_21_gram908_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram908_run32.bind (run row12112Orientation.signs 2 0xb1a5a1b4))).map Grid.toRows)
private def box12112_21_gram908_run64 : Option (Grid 12) := box12112_21_gram908_run64Rows.map Grid.ofRows
private theorem box12112_21_gram908_run64_eq : (box12112_21_gram908_run32.bind (run row12112Orientation.signs 2 0xb1a5a1b4)) = box12112_21_gram908_run64 := by decide +kernel

private theorem box12112_21_gram908_run : box12112_21_gram902_right.bind (run row12112Orientation.signs 66 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b38742964031432164304230403143214210b863b263439140319362439192717263b120b387a1947683b863b06393629162653261326032) = box12112_21_gram908_run64 :=
  run_from_eq row12112Orientation.signs 32 34 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b38742964031432164304230403143214210b863b263439140319362439192717263b120b387a1947683b863b06393629162653261326032 box12112_21_gram908_run0_eq (run_from_eq row12112Orientation.signs 32 2 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b432 box12112_21_gram908_run32_eq (box12112_21_gram908_run64_eq))

def box12112_21_gram908 : Tree 12 := .close 66 0xb1a5a1b4a15451838173b56381b271b2b172b342b142b432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4b172a142b4326432403143214230b38742964031432164304230403143214210b863b263439140319362439192717263b120b387a1947683b863b06393629162653261326032
private theorem box12112_21_gram908_checked : box12112_21_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram902_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram908_run (by decide +kernel)

def box12112_21_gram902 : Tree 12 := .split 7 0x4251513251626532927172836582 3 6 (89197175071735) box12112_21_gram903 box12112_21_gram908
private theorem box12112_21_gram902_checked : box12112_21_gram902.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram901_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram902_run box12112_21_gram902_left_eq box12112_21_gram902_right_eq box12112_21_gram903_checked box12112_21_gram908_checked

private def box12112_21_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram901_right.bind (run row12112Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12112_21_gram909_run0 : Option (Grid 12) := box12112_21_gram909_run0Rows.map Grid.ofRows
private theorem box12112_21_gram909_run0_eq : (box12112_21_gram901_right.bind (run row12112Orientation.signs 3 0x816286328132)) = box12112_21_gram909_run0 := by decide +kernel

private theorem box12112_21_gram909_run : box12112_21_gram901_right.bind (run row12112Orientation.signs 3 0x816286328132) = box12112_21_gram909_run0 :=
  box12112_21_gram909_run0_eq

def box12112_21_gram909 : Tree 12 := .close 3 0x816286328132
private theorem box12112_21_gram909_checked : box12112_21_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram901_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram909_run (by decide +kernel)

def box12112_21_gram901 : Tree 12 := .split 3 0x867376326132 2 8 (-70675871172964) box12112_21_gram902 box12112_21_gram909
private theorem box12112_21_gram901_checked : box12112_21_gram901.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram855_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram901_run box12112_21_gram901_left_eq box12112_21_gram901_right_eq box12112_21_gram902_checked box12112_21_gram909_checked

def box12112_21_gram855 : Tree 12 := .split 19 0x4210321021303210728321303210213032102130321021303210613021303210603272302130 3 6 (65466274463128) box12112_21_gram856 box12112_21_gram901
theorem box12112_21_gram855_checked : box12112_21_gram855.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram765_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram855_run box12112_21_gram855_left_eq box12112_21_gram855_right_eq box12112_21_gram856_checked box12112_21_gram901_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
