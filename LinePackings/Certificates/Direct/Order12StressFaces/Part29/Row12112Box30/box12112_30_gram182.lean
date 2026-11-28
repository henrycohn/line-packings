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
private def box12112_30_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram96_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130))).map Grid.toRows)
private def box12112_30_gram182_run0 : Option (Grid 12) := box12112_30_gram182_run0Rows.map Grid.ofRows
private theorem box12112_30_gram182_run0_eq : (box12112_30_gram96_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130)) = box12112_30_gram182_run0 := by decide +kernel

private theorem box12112_30_gram182_run : box12112_30_gram96_right.bind (run row12112Orientation.signs 7 0x9271917261307283726360322130) = box12112_30_gram182_run0 :=
  box12112_30_gram182_run0_eq

private def box12112_30_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram182_run0 0 0 3 6 (-48581038289651) false).map Grid.toRows)
private def box12112_30_gram182_left : Option (Grid 12) := box12112_30_gram182_leftRows.map Grid.ofRows
private theorem box12112_30_gram182_left_eq : splitChild? row12112Orientation.signs box12112_30_gram182_run0 0 0 3 6 (-48581038289651) false = box12112_30_gram182_left := by decide +kernel

private def box12112_30_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram182_run0 0 0 3 6 (-48581038289651) true).map Grid.toRows)
private def box12112_30_gram182_right : Option (Grid 12) := box12112_30_gram182_rightRows.map Grid.ofRows
private theorem box12112_30_gram182_right_eq : splitChild? row12112Orientation.signs box12112_30_gram182_run0 0 0 3 6 (-48581038289651) true = box12112_30_gram182_right := by decide +kernel

private def box12112_30_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram182_left.bind (run row12112Orientation.signs 15 0x829692859562863292718296729691729271729692867683867386326532))).map Grid.toRows)
private def box12112_30_gram183_run0 : Option (Grid 12) := box12112_30_gram183_run0Rows.map Grid.ofRows
private theorem box12112_30_gram183_run0_eq : (box12112_30_gram182_left.bind (run row12112Orientation.signs 15 0x829692859562863292718296729691729271729692867683867386326532)) = box12112_30_gram183_run0 := by decide +kernel

private theorem box12112_30_gram183_run : box12112_30_gram182_left.bind (run row12112Orientation.signs 15 0x829692859562863292718296729691729271729692867683867386326532) = box12112_30_gram183_run0 :=
  box12112_30_gram183_run0_eq

def box12112_30_gram183 : Tree 12 := .close 15 0x829692859562863292718296729691729271729692867683867386326532
private theorem box12112_30_gram183_checked : box12112_30_gram183.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram182_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram183_run (by decide +kernel)

private def box12112_30_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram182_right.bind (run row12112Orientation.signs 3 0x867372639362))).map Grid.toRows)
private def box12112_30_gram184_run0 : Option (Grid 12) := box12112_30_gram184_run0Rows.map Grid.ofRows
private theorem box12112_30_gram184_run0_eq : (box12112_30_gram182_right.bind (run row12112Orientation.signs 3 0x867372639362)) = box12112_30_gram184_run0 := by decide +kernel

private theorem box12112_30_gram184_run : box12112_30_gram182_right.bind (run row12112Orientation.signs 3 0x867372639362) = box12112_30_gram184_run0 :=
  box12112_30_gram184_run0_eq

private def box12112_30_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram184_run0 0 0 2 8 (-139648579185436) false).map Grid.toRows)
private def box12112_30_gram184_left : Option (Grid 12) := box12112_30_gram184_leftRows.map Grid.ofRows
private theorem box12112_30_gram184_left_eq : splitChild? row12112Orientation.signs box12112_30_gram184_run0 0 0 2 8 (-139648579185436) false = box12112_30_gram184_left := by decide +kernel

private def box12112_30_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram184_run0 0 0 2 8 (-139648579185436) true).map Grid.toRows)
private def box12112_30_gram184_right : Option (Grid 12) := box12112_30_gram184_rightRows.map Grid.ofRows
private theorem box12112_30_gram184_right_eq : splitChild? row12112Orientation.signs box12112_30_gram184_run0 0 0 2 8 (-139648579185436) true = box12112_30_gram184_right := by decide +kernel

private def box12112_30_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram184_left.bind (run row12112Orientation.signs 9 0x972121303298829692867283918386328132))).map Grid.toRows)
private def box12112_30_gram185_run0 : Option (Grid 12) := box12112_30_gram185_run0Rows.map Grid.ofRows
private theorem box12112_30_gram185_run0_eq : (box12112_30_gram184_left.bind (run row12112Orientation.signs 9 0x972121303298829692867283918386328132)) = box12112_30_gram185_run0 := by decide +kernel

private theorem box12112_30_gram185_run : box12112_30_gram184_left.bind (run row12112Orientation.signs 9 0x972121303298829692867283918386328132) = box12112_30_gram185_run0 :=
  box12112_30_gram185_run0_eq

def box12112_30_gram185 : Tree 12 := .close 9 0x972121303298829692867283918386328132
private theorem box12112_30_gram185_checked : box12112_30_gram185.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram184_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram185_run (by decide +kernel)

private theorem box12112_30_gram186_run : box12112_30_gram184_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram184_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram184_right

private def box12112_30_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram184_right 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram186_left : Option (Grid 12) := box12112_30_gram186_leftRows.map Grid.ofRows
private theorem box12112_30_gram186_left_eq : splitChild? row12112Orientation.signs box12112_30_gram184_right 0 0 2 3 (65741698045356) false = box12112_30_gram186_left := by decide +kernel

private def box12112_30_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram184_right 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram186_right : Option (Grid 12) := box12112_30_gram186_rightRows.map Grid.ofRows
private theorem box12112_30_gram186_right_eq : splitChild? row12112Orientation.signs box12112_30_gram184_right 0 0 2 3 (65741698045356) true = box12112_30_gram186_right := by decide +kernel

private def box12112_30_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram186_left.bind (run row12112Orientation.signs 9 0x927191839362713292717283863281322130))).map Grid.toRows)
private def box12112_30_gram187_run0 : Option (Grid 12) := box12112_30_gram187_run0Rows.map Grid.ofRows
private theorem box12112_30_gram187_run0_eq : (box12112_30_gram186_left.bind (run row12112Orientation.signs 9 0x927191839362713292717283863281322130)) = box12112_30_gram187_run0 := by decide +kernel

private theorem box12112_30_gram187_run : box12112_30_gram186_left.bind (run row12112Orientation.signs 9 0x927191839362713292717283863281322130) = box12112_30_gram187_run0 :=
  box12112_30_gram187_run0_eq

private def box12112_30_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram187_run0 0 0 3 6 (-36849439290305) false).map Grid.toRows)
private def box12112_30_gram187_left : Option (Grid 12) := box12112_30_gram187_leftRows.map Grid.ofRows
private theorem box12112_30_gram187_left_eq : splitChild? row12112Orientation.signs box12112_30_gram187_run0 0 0 3 6 (-36849439290305) false = box12112_30_gram187_left := by decide +kernel

private def box12112_30_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram187_run0 0 0 3 6 (-36849439290305) true).map Grid.toRows)
private def box12112_30_gram187_right : Option (Grid 12) := box12112_30_gram187_rightRows.map Grid.ofRows
private theorem box12112_30_gram187_right_eq : splitChild? row12112Orientation.signs box12112_30_gram187_run0 0 0 3 6 (-36849439290305) true = box12112_30_gram187_right := by decide +kernel

private def box12112_30_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram187_left.bind (run row12112Orientation.signs 18 0x829692859562863265329271829672967683918393628632713282969286867372638632))).map Grid.toRows)
private def box12112_30_gram188_run0 : Option (Grid 12) := box12112_30_gram188_run0Rows.map Grid.ofRows
private theorem box12112_30_gram188_run0_eq : (box12112_30_gram187_left.bind (run row12112Orientation.signs 18 0x829692859562863265329271829672967683918393628632713282969286867372638632)) = box12112_30_gram188_run0 := by decide +kernel

private theorem box12112_30_gram188_run : box12112_30_gram187_left.bind (run row12112Orientation.signs 18 0x829692859562863265329271829672967683918393628632713282969286867372638632) = box12112_30_gram188_run0 :=
  box12112_30_gram188_run0_eq

def box12112_30_gram188 : Tree 12 := .close 18 0x829692859562863265329271829672967683918393628632713282969286867372638632
private theorem box12112_30_gram188_checked : box12112_30_gram188.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram187_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram188_run (by decide +kernel)

private def box12112_30_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram187_right.bind (run row12112Orientation.signs 11 0x92719183936271329286867372635063653261326032))).map Grid.toRows)
private def box12112_30_gram189_run0 : Option (Grid 12) := box12112_30_gram189_run0Rows.map Grid.ofRows
private theorem box12112_30_gram189_run0_eq : (box12112_30_gram187_right.bind (run row12112Orientation.signs 11 0x92719183936271329286867372635063653261326032)) = box12112_30_gram189_run0 := by decide +kernel

private theorem box12112_30_gram189_run : box12112_30_gram187_right.bind (run row12112Orientation.signs 11 0x92719183936271329286867372635063653261326032) = box12112_30_gram189_run0 :=
  box12112_30_gram189_run0_eq

private def box12112_30_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram189_run0 0 0 2 8 (-129671917505112) false).map Grid.toRows)
private def box12112_30_gram189_left : Option (Grid 12) := box12112_30_gram189_leftRows.map Grid.ofRows
private theorem box12112_30_gram189_left_eq : splitChild? row12112Orientation.signs box12112_30_gram189_run0 0 0 2 8 (-129671917505112) false = box12112_30_gram189_left := by decide +kernel

private def box12112_30_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram189_run0 0 0 2 8 (-129671917505112) true).map Grid.toRows)
private def box12112_30_gram189_right : Option (Grid 12) := box12112_30_gram189_rightRows.map Grid.ofRows
private theorem box12112_30_gram189_right_eq : splitChild? row12112Orientation.signs box12112_30_gram189_run0 0 0 2 8 (-129671917505112) true = box12112_30_gram189_right := by decide +kernel

private def box12112_30_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram189_left.bind (run row12112Orientation.signs 14 0x95636592958293825382956293629271829692867283918386328132))).map Grid.toRows)
private def box12112_30_gram190_run0 : Option (Grid 12) := box12112_30_gram190_run0Rows.map Grid.ofRows
private theorem box12112_30_gram190_run0_eq : (box12112_30_gram189_left.bind (run row12112Orientation.signs 14 0x95636592958293825382956293629271829692867283918386328132)) = box12112_30_gram190_run0 := by decide +kernel

private theorem box12112_30_gram190_run : box12112_30_gram189_left.bind (run row12112Orientation.signs 14 0x95636592958293825382956293629271829692867283918386328132) = box12112_30_gram190_run0 :=
  box12112_30_gram190_run0_eq

def box12112_30_gram190 : Tree 12 := .close 14 0x95636592958293825382956293629271829692867283918386328132
private theorem box12112_30_gram190_checked : box12112_30_gram190.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram189_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram190_run (by decide +kernel)

private def box12112_30_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram189_right.bind (run row12112Orientation.signs 32 0x842184904296819692866483849143914081927186906198819690869183806393628132849192719071869092869065918381638063958265829362863292719071928691838673936290627632713270325032928672838132))).map Grid.toRows)
private def box12112_30_gram191_run0 : Option (Grid 12) := box12112_30_gram191_run0Rows.map Grid.ofRows
private theorem box12112_30_gram191_run0_eq : (box12112_30_gram189_right.bind (run row12112Orientation.signs 32 0x842184904296819692866483849143914081927186906198819690869183806393628132849192719071869092869065918381638063958265829362863292719071928691838673936290627632713270325032928672838132)) = box12112_30_gram191_run0 := by decide +kernel

private def box12112_30_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram191_run0.bind (run row12112Orientation.signs 13 0x8421849042968196928664838491439140819271869061988196))).map Grid.toRows)
private def box12112_30_gram191_run32 : Option (Grid 12) := box12112_30_gram191_run32Rows.map Grid.ofRows
private theorem box12112_30_gram191_run32_eq : (box12112_30_gram191_run0.bind (run row12112Orientation.signs 13 0x8421849042968196928664838491439140819271869061988196)) = box12112_30_gram191_run32 := by decide +kernel

private theorem box12112_30_gram191_run : box12112_30_gram189_right.bind (run row12112Orientation.signs 45 0x842184904296819692866483849143914081927186906198819690869183806393628132849192719071869092869065918381638063958265829362863292719071928691838673936290627632713270325032928672838132) = box12112_30_gram191_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x842184904296819692866483849143914081927186906198819690869183806393628132849192719071869092869065918381638063958265829362863292719071928691838673936290627632713270325032928672838132 box12112_30_gram191_run0_eq (box12112_30_gram191_run32_eq)

def box12112_30_gram191 : Tree 12 := .close 45 0x842184904296819692866483849143914081927186906198819690869183806393628132849192719071869092869065918381638063958265829362863292719071928691838673936290627632713270325032928672838132
private theorem box12112_30_gram191_checked : box12112_30_gram191.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram189_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram191_run (by decide +kernel)

def box12112_30_gram189 : Tree 12 := .split 11 0x92719183936271329286867372635063653261326032 2 8 (-129671917505112) box12112_30_gram190 box12112_30_gram191
private theorem box12112_30_gram189_checked : box12112_30_gram189.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram187_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram189_run box12112_30_gram189_left_eq box12112_30_gram189_right_eq box12112_30_gram190_checked box12112_30_gram191_checked

def box12112_30_gram187 : Tree 12 := .split 9 0x927191839362713292717283863281322130 3 6 (-36849439290305) box12112_30_gram188 box12112_30_gram189
private theorem box12112_30_gram187_checked : box12112_30_gram187.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram186_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram187_run box12112_30_gram187_left_eq box12112_30_gram187_right_eq box12112_30_gram188_checked box12112_30_gram189_checked

private def box12112_30_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram186_right.bind (run row12112Orientation.signs 5 0x80328296863292712130))).map Grid.toRows)
private def box12112_30_gram192_run0 : Option (Grid 12) := box12112_30_gram192_run0Rows.map Grid.ofRows
private theorem box12112_30_gram192_run0_eq : (box12112_30_gram186_right.bind (run row12112Orientation.signs 5 0x80328296863292712130)) = box12112_30_gram192_run0 := by decide +kernel

private theorem box12112_30_gram192_run : box12112_30_gram186_right.bind (run row12112Orientation.signs 5 0x80328296863292712130) = box12112_30_gram192_run0 :=
  box12112_30_gram192_run0_eq

def box12112_30_gram192 : Tree 12 := .close 5 0x80328296863292712130
private theorem box12112_30_gram192_checked : box12112_30_gram192.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram186_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram192_run (by decide +kernel)

def box12112_30_gram186 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram187 box12112_30_gram192
private theorem box12112_30_gram186_checked : box12112_30_gram186.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram184_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram186_run box12112_30_gram186_left_eq box12112_30_gram186_right_eq box12112_30_gram187_checked box12112_30_gram192_checked

def box12112_30_gram184 : Tree 12 := .split 3 0x867372639362 2 8 (-139648579185436) box12112_30_gram185 box12112_30_gram186
private theorem box12112_30_gram184_checked : box12112_30_gram184.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram182_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram184_run box12112_30_gram184_left_eq box12112_30_gram184_right_eq box12112_30_gram185_checked box12112_30_gram186_checked

def box12112_30_gram182 : Tree 12 := .split 7 0x9271917261307283726360322130 3 6 (-48581038289651) box12112_30_gram183 box12112_30_gram184
theorem box12112_30_gram182_checked : box12112_30_gram182.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram182_run box12112_30_gram182_left_eq box12112_30_gram182_right_eq box12112_30_gram183_checked box12112_30_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
