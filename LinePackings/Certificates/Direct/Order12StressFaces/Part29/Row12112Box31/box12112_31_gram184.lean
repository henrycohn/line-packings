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
private def box12112_31_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram96_right.bind (run row12112Orientation.signs 6 0x927191726120728372632130))).map Grid.toRows)
private def box12112_31_gram184_run0 : Option (Grid 12) := box12112_31_gram184_run0Rows.map Grid.ofRows
private theorem box12112_31_gram184_run0_eq : (box12112_31_gram96_right.bind (run row12112Orientation.signs 6 0x927191726120728372632130)) = box12112_31_gram184_run0 := by decide +kernel

private theorem box12112_31_gram184_run : box12112_31_gram96_right.bind (run row12112Orientation.signs 6 0x927191726120728372632130) = box12112_31_gram184_run0 :=
  box12112_31_gram184_run0_eq

private def box12112_31_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram184_run0 0 0 3 6 (-48061712914222) false).map Grid.toRows)
private def box12112_31_gram184_left : Option (Grid 12) := box12112_31_gram184_leftRows.map Grid.ofRows
private theorem box12112_31_gram184_left_eq : splitChild? row12112Orientation.signs box12112_31_gram184_run0 0 0 3 6 (-48061712914222) false = box12112_31_gram184_left := by decide +kernel

private def box12112_31_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram184_run0 0 0 3 6 (-48061712914222) true).map Grid.toRows)
private def box12112_31_gram184_right : Option (Grid 12) := box12112_31_gram184_rightRows.map Grid.ofRows
private theorem box12112_31_gram184_right_eq : splitChild? row12112Orientation.signs box12112_31_gram184_run0 0 0 3 6 (-48061712914222) true = box12112_31_gram184_right := by decide +kernel

private def box12112_31_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram184_left.bind (run row12112Orientation.signs 16 0x8296928595628632927182969172713292717296928676838673726386326532))).map Grid.toRows)
private def box12112_31_gram185_run0 : Option (Grid 12) := box12112_31_gram185_run0Rows.map Grid.ofRows
private theorem box12112_31_gram185_run0_eq : (box12112_31_gram184_left.bind (run row12112Orientation.signs 16 0x8296928595628632927182969172713292717296928676838673726386326532)) = box12112_31_gram185_run0 := by decide +kernel

private theorem box12112_31_gram185_run : box12112_31_gram184_left.bind (run row12112Orientation.signs 16 0x8296928595628632927182969172713292717296928676838673726386326532) = box12112_31_gram185_run0 :=
  box12112_31_gram185_run0_eq

def box12112_31_gram185 : Tree 12 := .close 16 0x8296928595628632927182969172713292717296928676838673726386326532
private theorem box12112_31_gram185_checked : box12112_31_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram185_run (by decide +kernel)

private def box12112_31_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram184_right.bind (run row12112Orientation.signs 3 0x867372639362))).map Grid.toRows)
private def box12112_31_gram186_run0 : Option (Grid 12) := box12112_31_gram186_run0Rows.map Grid.ofRows
private theorem box12112_31_gram186_run0_eq : (box12112_31_gram184_right.bind (run row12112Orientation.signs 3 0x867372639362)) = box12112_31_gram186_run0 := by decide +kernel

private theorem box12112_31_gram186_run : box12112_31_gram184_right.bind (run row12112Orientation.signs 3 0x867372639362) = box12112_31_gram186_run0 :=
  box12112_31_gram186_run0_eq

private def box12112_31_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram186_run0 0 0 2 8 (-139655486737192) false).map Grid.toRows)
private def box12112_31_gram186_left : Option (Grid 12) := box12112_31_gram186_leftRows.map Grid.ofRows
private theorem box12112_31_gram186_left_eq : splitChild? row12112Orientation.signs box12112_31_gram186_run0 0 0 2 8 (-139655486737192) false = box12112_31_gram186_left := by decide +kernel

private def box12112_31_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram186_run0 0 0 2 8 (-139655486737192) true).map Grid.toRows)
private def box12112_31_gram186_right : Option (Grid 12) := box12112_31_gram186_rightRows.map Grid.ofRows
private theorem box12112_31_gram186_right_eq : splitChild? row12112Orientation.signs box12112_31_gram186_run0 0 0 2 8 (-139655486737192) true = box12112_31_gram186_right := by decide +kernel

private def box12112_31_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram186_left.bind (run row12112Orientation.signs 7 0x9721213032988296928672838632))).map Grid.toRows)
private def box12112_31_gram187_run0 : Option (Grid 12) := box12112_31_gram187_run0Rows.map Grid.ofRows
private theorem box12112_31_gram187_run0_eq : (box12112_31_gram186_left.bind (run row12112Orientation.signs 7 0x9721213032988296928672838632)) = box12112_31_gram187_run0 := by decide +kernel

private theorem box12112_31_gram187_run : box12112_31_gram186_left.bind (run row12112Orientation.signs 7 0x9721213032988296928672838632) = box12112_31_gram187_run0 :=
  box12112_31_gram187_run0_eq

def box12112_31_gram187 : Tree 12 := .close 7 0x9721213032988296928672838632
private theorem box12112_31_gram187_checked : box12112_31_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram186_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram187_run (by decide +kernel)

private theorem box12112_31_gram188_run : box12112_31_gram186_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram186_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram186_right

private def box12112_31_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram186_right 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram188_left : Option (Grid 12) := box12112_31_gram188_leftRows.map Grid.ofRows
private theorem box12112_31_gram188_left_eq : splitChild? row12112Orientation.signs box12112_31_gram186_right 0 0 2 3 (65859129172348) false = box12112_31_gram188_left := by decide +kernel

private def box12112_31_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram186_right 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram188_right : Option (Grid 12) := box12112_31_gram188_rightRows.map Grid.ofRows
private theorem box12112_31_gram188_right_eq : splitChild? row12112Orientation.signs box12112_31_gram186_right 0 0 2 3 (65859129172348) true = box12112_31_gram188_right := by decide +kernel

private def box12112_31_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram188_left.bind (run row12112Orientation.signs 9 0x927191839362713292717283863281322130))).map Grid.toRows)
private def box12112_31_gram189_run0 : Option (Grid 12) := box12112_31_gram189_run0Rows.map Grid.ofRows
private theorem box12112_31_gram189_run0_eq : (box12112_31_gram188_left.bind (run row12112Orientation.signs 9 0x927191839362713292717283863281322130)) = box12112_31_gram189_run0 := by decide +kernel

private theorem box12112_31_gram189_run : box12112_31_gram188_left.bind (run row12112Orientation.signs 9 0x927191839362713292717283863281322130) = box12112_31_gram189_run0 :=
  box12112_31_gram189_run0_eq

private def box12112_31_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram189_run0 0 0 3 6 (-36345323343147) false).map Grid.toRows)
private def box12112_31_gram189_left : Option (Grid 12) := box12112_31_gram189_leftRows.map Grid.ofRows
private theorem box12112_31_gram189_left_eq : splitChild? row12112Orientation.signs box12112_31_gram189_run0 0 0 3 6 (-36345323343147) false = box12112_31_gram189_left := by decide +kernel

private def box12112_31_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram189_run0 0 0 3 6 (-36345323343147) true).map Grid.toRows)
private def box12112_31_gram189_right : Option (Grid 12) := box12112_31_gram189_rightRows.map Grid.ofRows
private theorem box12112_31_gram189_right_eq : splitChild? row12112Orientation.signs box12112_31_gram189_run0 0 0 3 6 (-36345323343147) true = box12112_31_gram189_right := by decide +kernel

private def box12112_31_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram189_left.bind (run row12112Orientation.signs 27 0x719697837683918386929362863281329271829672969286768391838692936286327132927182969286918386737263936286326132))).map Grid.toRows)
private def box12112_31_gram190_run0 : Option (Grid 12) := box12112_31_gram190_run0Rows.map Grid.ofRows
private theorem box12112_31_gram190_run0_eq : (box12112_31_gram189_left.bind (run row12112Orientation.signs 27 0x719697837683918386929362863281329271829672969286768391838692936286327132927182969286918386737263936286326132)) = box12112_31_gram190_run0 := by decide +kernel

private theorem box12112_31_gram190_run : box12112_31_gram189_left.bind (run row12112Orientation.signs 27 0x719697837683918386929362863281329271829672969286768391838692936286327132927182969286918386737263936286326132) = box12112_31_gram190_run0 :=
  box12112_31_gram190_run0_eq

def box12112_31_gram190 : Tree 12 := .close 27 0x719697837683918386929362863281329271829672969286768391838692936286327132927182969286918386737263936286326132
private theorem box12112_31_gram190_checked : box12112_31_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram190_run (by decide +kernel)

private def box12112_31_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram189_right.bind (run row12112Orientation.signs 8 0x92719183936290629286867361326032))).map Grid.toRows)
private def box12112_31_gram191_run0 : Option (Grid 12) := box12112_31_gram191_run0Rows.map Grid.ofRows
private theorem box12112_31_gram191_run0_eq : (box12112_31_gram189_right.bind (run row12112Orientation.signs 8 0x92719183936290629286867361326032)) = box12112_31_gram191_run0 := by decide +kernel

private theorem box12112_31_gram191_run : box12112_31_gram189_right.bind (run row12112Orientation.signs 8 0x92719183936290629286867361326032) = box12112_31_gram191_run0 :=
  box12112_31_gram191_run0_eq

private def box12112_31_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram191_run0 0 0 2 8 (-129858983812954) false).map Grid.toRows)
private def box12112_31_gram191_left : Option (Grid 12) := box12112_31_gram191_leftRows.map Grid.ofRows
private theorem box12112_31_gram191_left_eq : splitChild? row12112Orientation.signs box12112_31_gram191_run0 0 0 2 8 (-129858983812954) false = box12112_31_gram191_left := by decide +kernel

private def box12112_31_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram191_run0 0 0 2 8 (-129858983812954) true).map Grid.toRows)
private def box12112_31_gram191_right : Option (Grid 12) := box12112_31_gram191_rightRows.map Grid.ofRows
private theorem box12112_31_gram191_right_eq : splitChild? row12112Orientation.signs box12112_31_gram191_run0 0 0 2 8 (-129858983812954) true = box12112_31_gram191_right := by decide +kernel

private def box12112_31_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram191_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132))).map Grid.toRows)
private def box12112_31_gram192_run0 : Option (Grid 12) := box12112_31_gram192_run0Rows.map Grid.ofRows
private theorem box12112_31_gram192_run0_eq : (box12112_31_gram191_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132)) = box12112_31_gram192_run0 := by decide +kernel

private theorem box12112_31_gram192_run : box12112_31_gram191_left.bind (run row12112Orientation.signs 9 0x986286329271829692867283918386328132) = box12112_31_gram192_run0 :=
  box12112_31_gram192_run0_eq

def box12112_31_gram192 : Tree 12 := .close 9 0x986286329271829692867283918386328132
private theorem box12112_31_gram192_checked : box12112_31_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram191_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram192_run (by decide +kernel)

private def box12112_31_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram191_right.bind (run row12112Orientation.signs 32 0x864186908490619881969086849186906198819690869065816380639582917286909286906586929582956292719071928691838673936276326532713270329286728350828132))).map Grid.toRows)
private def box12112_31_gram193_run0 : Option (Grid 12) := box12112_31_gram193_run0Rows.map Grid.ofRows
private theorem box12112_31_gram193_run0_eq : (box12112_31_gram191_right.bind (run row12112Orientation.signs 32 0x864186908490619881969086849186906198819690869065816380639582917286909286906586929582956292719071928691838673936276326532713270329286728350828132)) = box12112_31_gram193_run0 := by decide +kernel

private def box12112_31_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram193_run0.bind (run row12112Orientation.signs 4 0x8641869084906198))).map Grid.toRows)
private def box12112_31_gram193_run32 : Option (Grid 12) := box12112_31_gram193_run32Rows.map Grid.ofRows
private theorem box12112_31_gram193_run32_eq : (box12112_31_gram193_run0.bind (run row12112Orientation.signs 4 0x8641869084906198)) = box12112_31_gram193_run32 := by decide +kernel

private theorem box12112_31_gram193_run : box12112_31_gram191_right.bind (run row12112Orientation.signs 36 0x864186908490619881969086849186906198819690869065816380639582917286909286906586929582956292719071928691838673936276326532713270329286728350828132) = box12112_31_gram193_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x864186908490619881969086849186906198819690869065816380639582917286909286906586929582956292719071928691838673936276326532713270329286728350828132 box12112_31_gram193_run0_eq (box12112_31_gram193_run32_eq)

def box12112_31_gram193 : Tree 12 := .close 36 0x864186908490619881969086849186906198819690869065816380639582917286909286906586929582956292719071928691838673936276326532713270329286728350828132
private theorem box12112_31_gram193_checked : box12112_31_gram193.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram191_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram193_run (by decide +kernel)

def box12112_31_gram191 : Tree 12 := .split 8 0x92719183936290629286867361326032 2 8 (-129858983812954) box12112_31_gram192 box12112_31_gram193
private theorem box12112_31_gram191_checked : box12112_31_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram189_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram191_run box12112_31_gram191_left_eq box12112_31_gram191_right_eq box12112_31_gram192_checked box12112_31_gram193_checked

def box12112_31_gram189 : Tree 12 := .split 9 0x927191839362713292717283863281322130 3 6 (-36345323343147) box12112_31_gram190 box12112_31_gram191
private theorem box12112_31_gram189_checked : box12112_31_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram188_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram189_run box12112_31_gram189_left_eq box12112_31_gram189_right_eq box12112_31_gram190_checked box12112_31_gram191_checked

private def box12112_31_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram188_right.bind (run row12112Orientation.signs 5 0x80328296863292712130))).map Grid.toRows)
private def box12112_31_gram194_run0 : Option (Grid 12) := box12112_31_gram194_run0Rows.map Grid.ofRows
private theorem box12112_31_gram194_run0_eq : (box12112_31_gram188_right.bind (run row12112Orientation.signs 5 0x80328296863292712130)) = box12112_31_gram194_run0 := by decide +kernel

private theorem box12112_31_gram194_run : box12112_31_gram188_right.bind (run row12112Orientation.signs 5 0x80328296863292712130) = box12112_31_gram194_run0 :=
  box12112_31_gram194_run0_eq

def box12112_31_gram194 : Tree 12 := .close 5 0x80328296863292712130
private theorem box12112_31_gram194_checked : box12112_31_gram194.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram188_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram194_run (by decide +kernel)

def box12112_31_gram188 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram189 box12112_31_gram194
private theorem box12112_31_gram188_checked : box12112_31_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram186_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram188_run box12112_31_gram188_left_eq box12112_31_gram188_right_eq box12112_31_gram189_checked box12112_31_gram194_checked

def box12112_31_gram186 : Tree 12 := .split 3 0x867372639362 2 8 (-139655486737192) box12112_31_gram187 box12112_31_gram188
private theorem box12112_31_gram186_checked : box12112_31_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram186_run box12112_31_gram186_left_eq box12112_31_gram186_right_eq box12112_31_gram187_checked box12112_31_gram188_checked

def box12112_31_gram184 : Tree 12 := .split 6 0x927191726120728372632130 3 6 (-48061712914222) box12112_31_gram185 box12112_31_gram186
theorem box12112_31_gram184_checked : box12112_31_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram184_run box12112_31_gram184_left_eq box12112_31_gram184_right_eq box12112_31_gram185_checked box12112_31_gram186_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
