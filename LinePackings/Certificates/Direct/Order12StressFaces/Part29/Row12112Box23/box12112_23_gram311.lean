module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram219_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_23_gram311_run0 : Option (Grid 12) := box12112_23_gram311_run0Rows.map Grid.ofRows
private theorem box12112_23_gram311_run0_eq : (box12112_23_gram219_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_23_gram311_run0 := by decide +kernel

private theorem box12112_23_gram311_run : box12112_23_gram219_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_23_gram311_run0 :=
  box12112_23_gram311_run0_eq

private def box12112_23_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram311_run0 0 0 3 6 (-4830060132401) false).map Grid.toRows)
private def box12112_23_gram311_left : Option (Grid 12) := box12112_23_gram311_leftRows.map Grid.ofRows
private theorem box12112_23_gram311_left_eq : splitChild? row12112Orientation.signs box12112_23_gram311_run0 0 0 3 6 (-4830060132401) false = box12112_23_gram311_left := by decide +kernel

private def box12112_23_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram311_run0 0 0 3 6 (-4830060132401) true).map Grid.toRows)
private def box12112_23_gram311_right : Option (Grid 12) := box12112_23_gram311_rightRows.map Grid.ofRows
private theorem box12112_23_gram311_right_eq : splitChild? row12112Orientation.signs box12112_23_gram311_run0 0 0 3 6 (-4830060132401) true = box12112_23_gram311_right := by decide +kernel

private def box12112_23_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram311_left.bind (run row12112Orientation.signs 8 0x93629271512086737263506365326032))).map Grid.toRows)
private def box12112_23_gram312_run0 : Option (Grid 12) := box12112_23_gram312_run0Rows.map Grid.ofRows
private theorem box12112_23_gram312_run0_eq : (box12112_23_gram311_left.bind (run row12112Orientation.signs 8 0x93629271512086737263506365326032)) = box12112_23_gram312_run0 := by decide +kernel

private theorem box12112_23_gram312_run : box12112_23_gram311_left.bind (run row12112Orientation.signs 8 0x93629271512086737263506365326032) = box12112_23_gram312_run0 :=
  box12112_23_gram312_run0_eq

private def box12112_23_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram312_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram312_left : Option (Grid 12) := box12112_23_gram312_leftRows.map Grid.ofRows
private theorem box12112_23_gram312_left_eq : splitChild? row12112Orientation.signs box12112_23_gram312_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram312_left := by decide +kernel

private def box12112_23_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram312_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram312_right : Option (Grid 12) := box12112_23_gram312_rightRows.map Grid.ofRows
private theorem box12112_23_gram312_right_eq : splitChild? row12112Orientation.signs box12112_23_gram312_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram312_right := by decide +kernel

private def box12112_23_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram312_left.bind (run row12112Orientation.signs 21 0x819691838692936281528632813261325132213032988296928686929362927192867283918386328132))).map Grid.toRows)
private def box12112_23_gram313_run0 : Option (Grid 12) := box12112_23_gram313_run0Rows.map Grid.ofRows
private theorem box12112_23_gram313_run0_eq : (box12112_23_gram312_left.bind (run row12112Orientation.signs 21 0x819691838692936281528632813261325132213032988296928686929362927192867283918386328132)) = box12112_23_gram313_run0 := by decide +kernel

private theorem box12112_23_gram313_run : box12112_23_gram312_left.bind (run row12112Orientation.signs 21 0x819691838692936281528632813261325132213032988296928686929362927192867283918386328132) = box12112_23_gram313_run0 :=
  box12112_23_gram313_run0_eq

def box12112_23_gram313 : Tree 12 := .close 21 0x819691838692936281528632813261325132213032988296928686929362927192867283918386328132
private theorem box12112_23_gram313_checked : box12112_23_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram313_run (by decide +kernel)

private theorem box12112_23_gram314_run : box12112_23_gram312_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram312_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram312_right

private def box12112_23_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram312_right 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram314_left : Option (Grid 12) := box12112_23_gram314_leftRows.map Grid.ofRows
private theorem box12112_23_gram314_left_eq : splitChild? row12112Orientation.signs box12112_23_gram312_right 0 0 2 3 (64852635595347) false = box12112_23_gram314_left := by decide +kernel

private def box12112_23_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram312_right 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram314_right : Option (Grid 12) := box12112_23_gram314_rightRows.map Grid.ofRows
private theorem box12112_23_gram314_right_eq : splitChild? row12112Orientation.signs box12112_23_gram312_right 0 0 2 3 (64852635595347) true = box12112_23_gram314_right := by decide +kernel

private def box12112_23_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram314_left.bind (run row12112Orientation.signs 3 0x513292712130))).map Grid.toRows)
private def box12112_23_gram315_run0 : Option (Grid 12) := box12112_23_gram315_run0Rows.map Grid.ofRows
private theorem box12112_23_gram315_run0_eq : (box12112_23_gram314_left.bind (run row12112Orientation.signs 3 0x513292712130)) = box12112_23_gram315_run0 := by decide +kernel

private theorem box12112_23_gram315_run : box12112_23_gram314_left.bind (run row12112Orientation.signs 3 0x513292712130) = box12112_23_gram315_run0 :=
  box12112_23_gram315_run0_eq

private def box12112_23_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram315_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram315_left : Option (Grid 12) := box12112_23_gram315_leftRows.map Grid.ofRows
private theorem box12112_23_gram315_left_eq : splitChild? row12112Orientation.signs box12112_23_gram315_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram315_left := by decide +kernel

private def box12112_23_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram315_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram315_right : Option (Grid 12) := box12112_23_gram315_rightRows.map Grid.ofRows
private theorem box12112_23_gram315_right_eq : splitChild? row12112Orientation.signs box12112_23_gram315_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram315_right := by decide +kernel

private def box12112_23_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram315_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032))).map Grid.toRows)
private def box12112_23_gram316_run0 : Option (Grid 12) := box12112_23_gram316_run0Rows.map Grid.ofRows
private theorem box12112_23_gram316_run0_eq : (box12112_23_gram315_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032)) = box12112_23_gram316_run0 := by decide +kernel

private theorem box12112_23_gram316_run : box12112_23_gram315_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032) = box12112_23_gram316_run0 :=
  box12112_23_gram316_run0_eq

private def box12112_23_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram316_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram316_left : Option (Grid 12) := box12112_23_gram316_leftRows.map Grid.ofRows
private theorem box12112_23_gram316_left_eq : splitChild? row12112Orientation.signs box12112_23_gram316_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram316_left := by decide +kernel

private def box12112_23_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram316_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram316_right : Option (Grid 12) := box12112_23_gram316_rightRows.map Grid.ofRows
private theorem box12112_23_gram316_right_eq : splitChild? row12112Orientation.signs box12112_23_gram316_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram316_right := by decide +kernel

private def box12112_23_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram316_left.bind (run row12112Orientation.signs 22 0x6321619881968193918386929362927192867285918386929362927175219286728391837183815286328132))).map Grid.toRows)
private def box12112_23_gram317_run0 : Option (Grid 12) := box12112_23_gram317_run0Rows.map Grid.ofRows
private theorem box12112_23_gram317_run0_eq : (box12112_23_gram316_left.bind (run row12112Orientation.signs 22 0x6321619881968193918386929362927192867285918386929362927175219286728391837183815286328132)) = box12112_23_gram317_run0 := by decide +kernel

private theorem box12112_23_gram317_run : box12112_23_gram316_left.bind (run row12112Orientation.signs 22 0x6321619881968193918386929362927192867285918386929362927175219286728391837183815286328132) = box12112_23_gram317_run0 :=
  box12112_23_gram317_run0_eq

def box12112_23_gram317 : Tree 12 := .close 22 0x6321619881968193918386929362927192867285918386929362927175219286728391837183815286328132
private theorem box12112_23_gram317_checked : box12112_23_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram316_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram317_run (by decide +kernel)

private def box12112_23_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram316_right.bind (run row12112Orientation.signs 32 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b263806395826582b3729562849192719071869090659183b2639582b37293628132927190719286b27676838163806386326532713270325032728391835382508286528132))).map Grid.toRows)
private def box12112_23_gram318_run0 : Option (Grid 12) := box12112_23_gram318_run0Rows.map Grid.ofRows
private theorem box12112_23_gram318_run0_eq : (box12112_23_gram316_right.bind (run row12112Orientation.signs 32 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b263806395826582b3729562849192719071869090659183b2639582b37293628132927190719286b27676838163806386326532713270325032728391835382508286528132)) = box12112_23_gram318_run0 := by decide +kernel

private def box12112_23_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram318_run0.bind (run row12112Orientation.signs 25 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b26380639582))).map Grid.toRows)
private def box12112_23_gram318_run32 : Option (Grid 12) := box12112_23_gram318_run32Rows.map Grid.ofRows
private theorem box12112_23_gram318_run32_eq : (box12112_23_gram318_run0.bind (run row12112Orientation.signs 25 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b26380639582)) = box12112_23_gram318_run32 := by decide +kernel

private theorem box12112_23_gram318_run : box12112_23_gram316_right.bind (run row12112Orientation.signs 57 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b263806395826582b3729562849192719071869090659183b2639582b37293628132927190719286b27676838163806386326532713270325032728391835382508286528132) = box12112_23_gram318_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b263806395826582b3729562849192719071869090659183b2639582b37293628132927190719286b27676838163806386326532713270325032728391835382508286528132 box12112_23_gram318_run0_eq (box12112_23_gram318_run32_eq)

def box12112_23_gram318 : Tree 12 := .close 57 0xb873b84343b2b372b342b4324281846143218690849043104210429692869086b263b3724081869064809065b263806395826582b3729562849192719071869090659183b2639582b37293628132927190719286b27676838163806386326532713270325032728391835382508286528132
private theorem box12112_23_gram318_checked : box12112_23_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram316_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram318_run (by decide +kernel)

def box12112_23_gram316 : Tree 12 := .split 7 0x8673726393629062653261326032 2 8 (-128517674419538) box12112_23_gram317 box12112_23_gram318
private theorem box12112_23_gram316_checked : box12112_23_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram315_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram316_run box12112_23_gram316_left_eq box12112_23_gram316_right_eq box12112_23_gram317_checked box12112_23_gram318_checked

private def box12112_23_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram315_right.bind (run row12112Orientation.signs 4 0x9362906265326132))).map Grid.toRows)
private def box12112_23_gram319_run0 : Option (Grid 12) := box12112_23_gram319_run0Rows.map Grid.ofRows
private theorem box12112_23_gram319_run0_eq : (box12112_23_gram315_right.bind (run row12112Orientation.signs 4 0x9362906265326132)) = box12112_23_gram319_run0 := by decide +kernel

private theorem box12112_23_gram319_run : box12112_23_gram315_right.bind (run row12112Orientation.signs 4 0x9362906265326132) = box12112_23_gram319_run0 :=
  box12112_23_gram319_run0_eq

private def box12112_23_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram319_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram319_left : Option (Grid 12) := box12112_23_gram319_leftRows.map Grid.ofRows
private theorem box12112_23_gram319_left_eq : splitChild? row12112Orientation.signs box12112_23_gram319_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram319_left := by decide +kernel

private def box12112_23_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram319_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram319_right : Option (Grid 12) := box12112_23_gram319_rightRows.map Grid.ofRows
private theorem box12112_23_gram319_right_eq : splitChild? row12112Orientation.signs box12112_23_gram319_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram319_right := by decide +kernel

private def box12112_23_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram319_left.bind (run row12112Orientation.signs 11 0x71327285752172857063752176837283918386328132))).map Grid.toRows)
private def box12112_23_gram320_run0 : Option (Grid 12) := box12112_23_gram320_run0Rows.map Grid.ofRows
private theorem box12112_23_gram320_run0_eq : (box12112_23_gram319_left.bind (run row12112Orientation.signs 11 0x71327285752172857063752176837283918386328132)) = box12112_23_gram320_run0 := by decide +kernel

private theorem box12112_23_gram320_run : box12112_23_gram319_left.bind (run row12112Orientation.signs 11 0x71327285752172857063752176837283918386328132) = box12112_23_gram320_run0 :=
  box12112_23_gram320_run0_eq

private def box12112_23_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram320_run0 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram320_left : Option (Grid 12) := box12112_23_gram320_leftRows.map Grid.ofRows
private theorem box12112_23_gram320_left_eq : splitChild? row12112Orientation.signs box12112_23_gram320_run0 0 0 2 3 (58384166913199) false = box12112_23_gram320_left := by decide +kernel

private def box12112_23_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram320_run0 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram320_right : Option (Grid 12) := box12112_23_gram320_rightRows.map Grid.ofRows
private theorem box12112_23_gram320_right_eq : splitChild? row12112Orientation.signs box12112_23_gram320_run0 0 0 2 3 (58384166913199) true = box12112_23_gram320_right := by decide +kernel

private def box12112_23_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram320_left.bind (run row12112Orientation.signs 27 0x849184618690619881969086918393629062815290718690928690628652805265328132713261325132703260325032927190712130))).map Grid.toRows)
private def box12112_23_gram321_run0 : Option (Grid 12) := box12112_23_gram321_run0Rows.map Grid.ofRows
private theorem box12112_23_gram321_run0_eq : (box12112_23_gram320_left.bind (run row12112Orientation.signs 27 0x849184618690619881969086918393629062815290718690928690628652805265328132713261325132703260325032927190712130)) = box12112_23_gram321_run0 := by decide +kernel

private theorem box12112_23_gram321_run : box12112_23_gram320_left.bind (run row12112Orientation.signs 27 0x849184618690619881969086918393629062815290718690928690628652805265328132713261325132703260325032927190712130) = box12112_23_gram321_run0 :=
  box12112_23_gram321_run0_eq

def box12112_23_gram321 : Tree 12 := .close 27 0x849184618690619881969086918393629062815290718690928690628652805265328132713261325132703260325032927190712130
private theorem box12112_23_gram321_checked : box12112_23_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram320_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram321_run (by decide +kernel)

private def box12112_23_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram320_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_23_gram322_run0 : Option (Grid 12) := box12112_23_gram322_run0Rows.map Grid.ofRows
private theorem box12112_23_gram322_run0_eq : (box12112_23_gram320_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_23_gram322_run0 := by decide +kernel

private theorem box12112_23_gram322_run : box12112_23_gram320_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_23_gram322_run0 :=
  box12112_23_gram322_run0_eq

def box12112_23_gram322 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_23_gram322_checked : box12112_23_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram320_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram322_run (by decide +kernel)

def box12112_23_gram320 : Tree 12 := .split 11 0x71327285752172857063752176837283918386328132 2 3 (58384166913199) box12112_23_gram321 box12112_23_gram322
private theorem box12112_23_gram320_checked : box12112_23_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram319_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram320_run box12112_23_gram320_left_eq box12112_23_gram320_right_eq box12112_23_gram321_checked box12112_23_gram322_checked

private def box12112_23_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram319_right.bind (run row12112Orientation.signs 30 0x51bab172a152a2b172b1b1a5b563b263b372b172b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652))).map Grid.toRows)
private def box12112_23_gram323_run0 : Option (Grid 12) := box12112_23_gram323_run0Rows.map Grid.ofRows
private theorem box12112_23_gram323_run0_eq : (box12112_23_gram319_right.bind (run row12112Orientation.signs 30 0x51bab172a152a2b172b1b1a5b563b263b372b172b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652)) = box12112_23_gram323_run0 := by decide +kernel

private theorem box12112_23_gram323_run : box12112_23_gram319_right.bind (run row12112Orientation.signs 30 0x51bab172a152a2b172b1b1a5b563b263b372b172b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652) = box12112_23_gram323_run0 :=
  box12112_23_gram323_run0_eq

def box12112_23_gram323 : Tree 12 := .close 30 0x51bab172a152a2b172b1b1a5b563b263b372b172b263b372a1949183b263b3729362813292719286b276b16576838632653271325132728353828652
private theorem box12112_23_gram323_checked : box12112_23_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram319_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram323_run (by decide +kernel)

def box12112_23_gram319 : Tree 12 := .split 4 0x9362906265326132 2 8 (-128517674419538) box12112_23_gram320 box12112_23_gram323
private theorem box12112_23_gram319_checked : box12112_23_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram315_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram319_run box12112_23_gram319_left_eq box12112_23_gram319_right_eq box12112_23_gram320_checked box12112_23_gram323_checked

def box12112_23_gram315 : Tree 12 := .split 3 0x513292712130 3 6 (-16666236474296) box12112_23_gram316 box12112_23_gram319
private theorem box12112_23_gram315_checked : box12112_23_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram314_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram315_run box12112_23_gram315_left_eq box12112_23_gram315_right_eq box12112_23_gram316_checked box12112_23_gram319_checked

private def box12112_23_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram314_right.bind (run row12112Orientation.signs 7 0x9271728391838632813251322130))).map Grid.toRows)
private def box12112_23_gram324_run0 : Option (Grid 12) := box12112_23_gram324_run0Rows.map Grid.ofRows
private theorem box12112_23_gram324_run0_eq : (box12112_23_gram314_right.bind (run row12112Orientation.signs 7 0x9271728391838632813251322130)) = box12112_23_gram324_run0 := by decide +kernel

private theorem box12112_23_gram324_run : box12112_23_gram314_right.bind (run row12112Orientation.signs 7 0x9271728391838632813251322130) = box12112_23_gram324_run0 :=
  box12112_23_gram324_run0_eq

private def box12112_23_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram324_run0 0 0 3 6 (-16666236474296) false).map Grid.toRows)
private def box12112_23_gram324_left : Option (Grid 12) := box12112_23_gram324_leftRows.map Grid.ofRows
private theorem box12112_23_gram324_left_eq : splitChild? row12112Orientation.signs box12112_23_gram324_run0 0 0 3 6 (-16666236474296) false = box12112_23_gram324_left := by decide +kernel

private def box12112_23_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram324_run0 0 0 3 6 (-16666236474296) true).map Grid.toRows)
private def box12112_23_gram324_right : Option (Grid 12) := box12112_23_gram324_rightRows.map Grid.ofRows
private theorem box12112_23_gram324_right_eq : splitChild? row12112Orientation.signs box12112_23_gram324_run0 0 0 3 6 (-16666236474296) true = box12112_23_gram324_right := by decide +kernel

private def box12112_23_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram324_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632))).map Grid.toRows)
private def box12112_23_gram325_run0 : Option (Grid 12) := box12112_23_gram325_run0Rows.map Grid.ofRows
private theorem box12112_23_gram325_run0_eq : (box12112_23_gram324_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632)) = box12112_23_gram325_run0 := by decide +kernel

private theorem box12112_23_gram325_run : box12112_23_gram324_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632) = box12112_23_gram325_run0 :=
  box12112_23_gram325_run0_eq

def box12112_23_gram325 : Tree 12 := .close 8 0x98628632927182969286867372638632
private theorem box12112_23_gram325_checked : box12112_23_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram325_run (by decide +kernel)

private def box12112_23_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram324_right.bind (run row12112Orientation.signs 7 0x7063768386739362653261326032))).map Grid.toRows)
private def box12112_23_gram326_run0 : Option (Grid 12) := box12112_23_gram326_run0Rows.map Grid.ofRows
private theorem box12112_23_gram326_run0_eq : (box12112_23_gram324_right.bind (run row12112Orientation.signs 7 0x7063768386739362653261326032)) = box12112_23_gram326_run0 := by decide +kernel

private theorem box12112_23_gram326_run : box12112_23_gram324_right.bind (run row12112Orientation.signs 7 0x7063768386739362653261326032) = box12112_23_gram326_run0 :=
  box12112_23_gram326_run0_eq

private def box12112_23_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram326_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram326_left : Option (Grid 12) := box12112_23_gram326_leftRows.map Grid.ofRows
private theorem box12112_23_gram326_left_eq : splitChild? row12112Orientation.signs box12112_23_gram326_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram326_left := by decide +kernel

private def box12112_23_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram326_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram326_right : Option (Grid 12) := box12112_23_gram326_rightRows.map Grid.ofRows
private theorem box12112_23_gram326_right_eq : splitChild? row12112Orientation.signs box12112_23_gram326_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram326_right := by decide +kernel

private def box12112_23_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram326_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_23_gram327_run0 : Option (Grid 12) := box12112_23_gram327_run0Rows.map Grid.ofRows
private theorem box12112_23_gram327_run0_eq : (box12112_23_gram326_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_23_gram327_run0 := by decide +kernel

private theorem box12112_23_gram327_run : box12112_23_gram326_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_23_gram327_run0 :=
  box12112_23_gram327_run0_eq

def box12112_23_gram327 : Tree 12 := .close 2 0x82968632
private theorem box12112_23_gram327_checked : box12112_23_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram326_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram327_run (by decide +kernel)

private def box12112_23_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram326_right.bind (run row12112Orientation.signs 23 0x81969186869292716198928691837183816386909065958295629362927190719031928691837183508281528132))).map Grid.toRows)
private def box12112_23_gram328_run0 : Option (Grid 12) := box12112_23_gram328_run0Rows.map Grid.ofRows
private theorem box12112_23_gram328_run0_eq : (box12112_23_gram326_right.bind (run row12112Orientation.signs 23 0x81969186869292716198928691837183816386909065958295629362927190719031928691837183508281528132)) = box12112_23_gram328_run0 := by decide +kernel

private theorem box12112_23_gram328_run : box12112_23_gram326_right.bind (run row12112Orientation.signs 23 0x81969186869292716198928691837183816386909065958295629362927190719031928691837183508281528132) = box12112_23_gram328_run0 :=
  box12112_23_gram328_run0_eq

def box12112_23_gram328 : Tree 12 := .close 23 0x81969186869292716198928691837183816386909065958295629362927190719031928691837183508281528132
private theorem box12112_23_gram328_checked : box12112_23_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram326_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram328_run (by decide +kernel)

def box12112_23_gram326 : Tree 12 := .split 7 0x7063768386739362653261326032 2 8 (-128517674419538) box12112_23_gram327 box12112_23_gram328
private theorem box12112_23_gram326_checked : box12112_23_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram324_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram326_run box12112_23_gram326_left_eq box12112_23_gram326_right_eq box12112_23_gram327_checked box12112_23_gram328_checked

def box12112_23_gram324 : Tree 12 := .split 7 0x9271728391838632813251322130 3 6 (-16666236474296) box12112_23_gram325 box12112_23_gram326
private theorem box12112_23_gram324_checked : box12112_23_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram314_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram324_run box12112_23_gram324_left_eq box12112_23_gram324_right_eq box12112_23_gram325_checked box12112_23_gram326_checked

def box12112_23_gram314 : Tree 12 := .split 0 0x0 2 3 (64852635595347) box12112_23_gram315 box12112_23_gram324
private theorem box12112_23_gram314_checked : box12112_23_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram314_run box12112_23_gram314_left_eq box12112_23_gram314_right_eq box12112_23_gram315_checked box12112_23_gram324_checked

def box12112_23_gram312 : Tree 12 := .split 8 0x93629271512086737263506365326032 2 8 (-139903880076991) box12112_23_gram313 box12112_23_gram314
private theorem box12112_23_gram312_checked : box12112_23_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram311_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram312_run box12112_23_gram312_left_eq box12112_23_gram312_right_eq box12112_23_gram313_checked box12112_23_gram314_checked

private def box12112_23_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram311_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_23_gram329_run0 : Option (Grid 12) := box12112_23_gram329_run0Rows.map Grid.ofRows
private theorem box12112_23_gram329_run0_eq : (box12112_23_gram311_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_23_gram329_run0 := by decide +kernel

private theorem box12112_23_gram329_run : box12112_23_gram311_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_23_gram329_run0 :=
  box12112_23_gram329_run0_eq

private def box12112_23_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram329_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram329_left : Option (Grid 12) := box12112_23_gram329_leftRows.map Grid.ofRows
private theorem box12112_23_gram329_left_eq : splitChild? row12112Orientation.signs box12112_23_gram329_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram329_left := by decide +kernel

private def box12112_23_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram329_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram329_right : Option (Grid 12) := box12112_23_gram329_rightRows.map Grid.ofRows
private theorem box12112_23_gram329_right_eq : splitChild? row12112Orientation.signs box12112_23_gram329_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram329_right := by decide +kernel

private def box12112_23_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram329_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram330_run0 : Option (Grid 12) := box12112_23_gram330_run0Rows.map Grid.ofRows
private theorem box12112_23_gram330_run0_eq : (box12112_23_gram329_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram330_run0 := by decide +kernel

private theorem box12112_23_gram330_run : box12112_23_gram329_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram330_run0 :=
  box12112_23_gram330_run0_eq

private def box12112_23_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram330_run0 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram330_left : Option (Grid 12) := box12112_23_gram330_leftRows.map Grid.ofRows
private theorem box12112_23_gram330_left_eq : splitChild? row12112Orientation.signs box12112_23_gram330_run0 0 0 2 3 (64852635595347) false = box12112_23_gram330_left := by decide +kernel

private def box12112_23_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram330_run0 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram330_right : Option (Grid 12) := box12112_23_gram330_rightRows.map Grid.ofRows
private theorem box12112_23_gram330_right_eq : splitChild? row12112Orientation.signs box12112_23_gram330_run0 0 0 2 3 (64852635595347) true = box12112_23_gram330_right := by decide +kernel

private def box12112_23_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram330_left.bind (run row12112Orientation.signs 20 0x90717032927172854031752143917283918371839362906281528052863281325132503292712130))).map Grid.toRows)
private def box12112_23_gram331_run0 : Option (Grid 12) := box12112_23_gram331_run0Rows.map Grid.ofRows
private theorem box12112_23_gram331_run0_eq : (box12112_23_gram330_left.bind (run row12112Orientation.signs 20 0x90717032927172854031752143917283918371839362906281528052863281325132503292712130)) = box12112_23_gram331_run0 := by decide +kernel

private theorem box12112_23_gram331_run : box12112_23_gram330_left.bind (run row12112Orientation.signs 20 0x90717032927172854031752143917283918371839362906281528052863281325132503292712130) = box12112_23_gram331_run0 :=
  box12112_23_gram331_run0_eq

private def box12112_23_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram331_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram331_left : Option (Grid 12) := box12112_23_gram331_leftRows.map Grid.ofRows
private theorem box12112_23_gram331_left_eq : splitChild? row12112Orientation.signs box12112_23_gram331_run0 0 0 3 6 (7006116209494) false = box12112_23_gram331_left := by decide +kernel

private def box12112_23_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram331_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram331_right : Option (Grid 12) := box12112_23_gram331_rightRows.map Grid.ofRows
private theorem box12112_23_gram331_right_eq : splitChild? row12112Orientation.signs box12112_23_gram331_run0 0 0 3 6 (7006116209494) true = box12112_23_gram331_right := by decide +kernel

private def box12112_23_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram331_left.bind (run row12112Orientation.signs 5 0x80328296928686738632))).map Grid.toRows)
private def box12112_23_gram332_run0 : Option (Grid 12) := box12112_23_gram332_run0Rows.map Grid.ofRows
private theorem box12112_23_gram332_run0_eq : (box12112_23_gram331_left.bind (run row12112Orientation.signs 5 0x80328296928686738632)) = box12112_23_gram332_run0 := by decide +kernel

private theorem box12112_23_gram332_run : box12112_23_gram331_left.bind (run row12112Orientation.signs 5 0x80328296928686738632) = box12112_23_gram332_run0 :=
  box12112_23_gram332_run0_eq

def box12112_23_gram332 : Tree 12 := .close 5 0x80328296928686738632
private theorem box12112_23_gram332_checked : box12112_23_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram331_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram332_run (by decide +kernel)

private def box12112_23_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram331_right.bind (run row12112Orientation.signs 24 0x819661946481846186908490648061989086918381639362849190718690928691838673706393629062763261326032))).map Grid.toRows)
private def box12112_23_gram333_run0 : Option (Grid 12) := box12112_23_gram333_run0Rows.map Grid.ofRows
private theorem box12112_23_gram333_run0_eq : (box12112_23_gram331_right.bind (run row12112Orientation.signs 24 0x819661946481846186908490648061989086918381639362849190718690928691838673706393629062763261326032)) = box12112_23_gram333_run0 := by decide +kernel

private theorem box12112_23_gram333_run : box12112_23_gram331_right.bind (run row12112Orientation.signs 24 0x819661946481846186908490648061989086918381639362849190718690928691838673706393629062763261326032) = box12112_23_gram333_run0 :=
  box12112_23_gram333_run0_eq

def box12112_23_gram333 : Tree 12 := .close 24 0x819661946481846186908490648061989086918381639362849190718690928691838673706393629062763261326032
private theorem box12112_23_gram333_checked : box12112_23_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram331_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram333_run (by decide +kernel)

def box12112_23_gram331 : Tree 12 := .split 20 0x90717032927172854031752143917283918371839362906281528052863281325132503292712130 3 6 (7006116209494) box12112_23_gram332 box12112_23_gram333
private theorem box12112_23_gram331_checked : box12112_23_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram330_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram331_run box12112_23_gram331_left_eq box12112_23_gram331_right_eq box12112_23_gram332_checked box12112_23_gram333_checked

private def box12112_23_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram330_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_23_gram334_run0 : Option (Grid 12) := box12112_23_gram334_run0Rows.map Grid.ofRows
private theorem box12112_23_gram334_run0_eq : (box12112_23_gram330_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_23_gram334_run0 := by decide +kernel

private theorem box12112_23_gram334_run : box12112_23_gram330_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_23_gram334_run0 :=
  box12112_23_gram334_run0_eq

def box12112_23_gram334 : Tree 12 := .close 1 0x8032
private theorem box12112_23_gram334_checked : box12112_23_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram330_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram334_run (by decide +kernel)

def box12112_23_gram330 : Tree 12 := .split 1 0x7283 2 3 (64852635595347) box12112_23_gram331 box12112_23_gram334
private theorem box12112_23_gram330_checked : box12112_23_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram329_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram330_run box12112_23_gram330_left_eq box12112_23_gram330_right_eq box12112_23_gram331_checked box12112_23_gram334_checked

private theorem box12112_23_gram335_run : box12112_23_gram329_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram329_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram329_right

private def box12112_23_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram329_right 0 0 2 3 (64852635595347) false).map Grid.toRows)
private def box12112_23_gram335_left : Option (Grid 12) := box12112_23_gram335_leftRows.map Grid.ofRows
private theorem box12112_23_gram335_left_eq : splitChild? row12112Orientation.signs box12112_23_gram329_right 0 0 2 3 (64852635595347) false = box12112_23_gram335_left := by decide +kernel

private def box12112_23_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram329_right 0 0 2 3 (64852635595347) true).map Grid.toRows)
private def box12112_23_gram335_right : Option (Grid 12) := box12112_23_gram335_rightRows.map Grid.ofRows
private theorem box12112_23_gram335_right_eq : splitChild? row12112Orientation.signs box12112_23_gram329_right 0 0 2 3 (64852635595347) true = box12112_23_gram335_right := by decide +kernel

private def box12112_23_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram335_left.bind (run row12112Orientation.signs 10 0x7285927175217285b16275217283513250322130))).map Grid.toRows)
private def box12112_23_gram336_run0 : Option (Grid 12) := box12112_23_gram336_run0Rows.map Grid.ofRows
private theorem box12112_23_gram336_run0_eq : (box12112_23_gram335_left.bind (run row12112Orientation.signs 10 0x7285927175217285b16275217283513250322130)) = box12112_23_gram336_run0 := by decide +kernel

private theorem box12112_23_gram336_run : box12112_23_gram335_left.bind (run row12112Orientation.signs 10 0x7285927175217285b16275217283513250322130) = box12112_23_gram336_run0 :=
  box12112_23_gram336_run0_eq

private def box12112_23_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram336_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram336_left : Option (Grid 12) := box12112_23_gram336_leftRows.map Grid.ofRows
private theorem box12112_23_gram336_left_eq : splitChild? row12112Orientation.signs box12112_23_gram336_run0 0 0 3 6 (7006116209494) false = box12112_23_gram336_left := by decide +kernel

private def box12112_23_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram336_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram336_right : Option (Grid 12) := box12112_23_gram336_rightRows.map Grid.ofRows
private theorem box12112_23_gram336_right_eq : splitChild? row12112Orientation.signs box12112_23_gram336_run0 0 0 3 6 (7006116209494) true = box12112_23_gram336_right := by decide +kernel

private def box12112_23_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram336_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_23_gram337_run0 : Option (Grid 12) := box12112_23_gram337_run0Rows.map Grid.ofRows
private theorem box12112_23_gram337_run0_eq : (box12112_23_gram336_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_23_gram337_run0 := by decide +kernel

private theorem box12112_23_gram337_run : box12112_23_gram336_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_23_gram337_run0 :=
  box12112_23_gram337_run0_eq

private def box12112_23_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram337_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram337_left : Option (Grid 12) := box12112_23_gram337_leftRows.map Grid.ofRows
private theorem box12112_23_gram337_left_eq : splitChild? row12112Orientation.signs box12112_23_gram337_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram337_left := by decide +kernel

private def box12112_23_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram337_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram337_right : Option (Grid 12) := box12112_23_gram337_rightRows.map Grid.ofRows
private theorem box12112_23_gram337_right_eq : splitChild? row12112Orientation.signs box12112_23_gram337_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram337_right := by decide +kernel

private def box12112_23_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram337_left.bind (run row12112Orientation.signs 11 0xb38772857521b860b063b387b860b063728380528632))).map Grid.toRows)
private def box12112_23_gram338_run0 : Option (Grid 12) := box12112_23_gram338_run0Rows.map Grid.ofRows
private theorem box12112_23_gram338_run0_eq : (box12112_23_gram337_left.bind (run row12112Orientation.signs 11 0xb38772857521b860b063b387b860b063728380528632)) = box12112_23_gram338_run0 := by decide +kernel

private theorem box12112_23_gram338_run : box12112_23_gram337_left.bind (run row12112Orientation.signs 11 0xb38772857521b860b063b387b860b063728380528632) = box12112_23_gram338_run0 :=
  box12112_23_gram338_run0_eq

private def box12112_23_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram338_run0 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram338_left : Option (Grid 12) := box12112_23_gram338_leftRows.map Grid.ofRows
private theorem box12112_23_gram338_left_eq : splitChild? row12112Orientation.signs box12112_23_gram338_run0 0 0 2 3 (58384166913199) false = box12112_23_gram338_left := by decide +kernel

private def box12112_23_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram338_run0 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram338_right : Option (Grid 12) := box12112_23_gram338_rightRows.map Grid.ofRows
private theorem box12112_23_gram338_right_eq : splitChild? row12112Orientation.signs box12112_23_gram338_run0 0 0 2 3 (58384166913199) true = box12112_23_gram338_right := by decide +kernel

private def box12112_23_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram338_left.bind (run row12112Orientation.signs 25 0x81728152713272b151bab1a5b563b263b372b172a172a251b263b372653271325132a19472839183b2635382936281322130))).map Grid.toRows)
private def box12112_23_gram339_run0 : Option (Grid 12) := box12112_23_gram339_run0Rows.map Grid.ofRows
private theorem box12112_23_gram339_run0_eq : (box12112_23_gram338_left.bind (run row12112Orientation.signs 25 0x81728152713272b151bab1a5b563b263b372b172a172a251b263b372653271325132a19472839183b2635382936281322130)) = box12112_23_gram339_run0 := by decide +kernel

private theorem box12112_23_gram339_run : box12112_23_gram338_left.bind (run row12112Orientation.signs 25 0x81728152713272b151bab1a5b563b263b372b172a172a251b263b372653271325132a19472839183b2635382936281322130) = box12112_23_gram339_run0 :=
  box12112_23_gram339_run0_eq

def box12112_23_gram339 : Tree 12 := .close 25 0x81728152713272b151bab1a5b563b263b372b172a172a251b263b372653271325132a19472839183b2635382936281322130
private theorem box12112_23_gram339_checked : box12112_23_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram339_run (by decide +kernel)

private def box12112_23_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram338_right.bind (run row12112Orientation.signs 16 0x6198819681938692936292719286918393628652863265328132713261322130))).map Grid.toRows)
private def box12112_23_gram340_run0 : Option (Grid 12) := box12112_23_gram340_run0Rows.map Grid.ofRows
private theorem box12112_23_gram340_run0_eq : (box12112_23_gram338_right.bind (run row12112Orientation.signs 16 0x6198819681938692936292719286918393628652863265328132713261322130)) = box12112_23_gram340_run0 := by decide +kernel

private theorem box12112_23_gram340_run : box12112_23_gram338_right.bind (run row12112Orientation.signs 16 0x6198819681938692936292719286918393628652863265328132713261322130) = box12112_23_gram340_run0 :=
  box12112_23_gram340_run0_eq

def box12112_23_gram340 : Tree 12 := .close 16 0x6198819681938692936292719286918393628652863265328132713261322130
private theorem box12112_23_gram340_checked : box12112_23_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram340_run (by decide +kernel)

def box12112_23_gram338 : Tree 12 := .split 11 0xb38772857521b860b063b387b860b063728380528632 2 3 (58384166913199) box12112_23_gram339 box12112_23_gram340
private theorem box12112_23_gram338_checked : box12112_23_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram338_run box12112_23_gram338_left_eq box12112_23_gram338_right_eq box12112_23_gram339_checked box12112_23_gram340_checked

private def box12112_23_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram337_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372838152))).map Grid.toRows)
private def box12112_23_gram341_run0 : Option (Grid 12) := box12112_23_gram341_run0Rows.map Grid.ofRows
private theorem box12112_23_gram341_run0_eq : (box12112_23_gram337_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372838152)) = box12112_23_gram341_run0 := by decide +kernel

private theorem box12112_23_gram341_run : box12112_23_gram337_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372838152) = box12112_23_gram341_run0 :=
  box12112_23_gram341_run0_eq

private def box12112_23_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram341_run0 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram341_left : Option (Grid 12) := box12112_23_gram341_leftRows.map Grid.ofRows
private theorem box12112_23_gram341_left_eq : splitChild? row12112Orientation.signs box12112_23_gram341_run0 0 0 2 3 (58384166913199) false = box12112_23_gram341_left := by decide +kernel

private def box12112_23_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram341_run0 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram341_right : Option (Grid 12) := box12112_23_gram341_rightRows.map Grid.ofRows
private theorem box12112_23_gram341_right_eq : splitChild? row12112Orientation.signs box12112_23_gram341_run0 0 0 2 3 (58384166913199) true = box12112_23_gram341_right := by decide +kernel

private def box12112_23_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram341_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_23_gram342_run0 : Option (Grid 12) := box12112_23_gram342_run0Rows.map Grid.ofRows
private theorem box12112_23_gram342_run0_eq : (box12112_23_gram341_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_23_gram342_run0 := by decide +kernel

private theorem box12112_23_gram342_run : box12112_23_gram341_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130) = box12112_23_gram342_run0 :=
  box12112_23_gram342_run0_eq

def box12112_23_gram342 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_23_gram342_checked : box12112_23_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram342_run (by decide +kernel)

private def box12112_23_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram341_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130))).map Grid.toRows)
private def box12112_23_gram343_run0 : Option (Grid 12) := box12112_23_gram343_run0Rows.map Grid.ofRows
private theorem box12112_23_gram343_run0_eq : (box12112_23_gram341_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130)) = box12112_23_gram343_run0 := by decide +kernel

private theorem box12112_23_gram343_run : box12112_23_gram341_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b37293626532b132813251322130) = box12112_23_gram343_run0 :=
  box12112_23_gram343_run0_eq

def box12112_23_gram343 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b37293626532b132813251322130
private theorem box12112_23_gram343_checked : box12112_23_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram343_run (by decide +kernel)

def box12112_23_gram341 : Tree 12 := .split 7 0xb263b372b263b372b26372838152 2 3 (58384166913199) box12112_23_gram342 box12112_23_gram343
private theorem box12112_23_gram341_checked : box12112_23_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram341_run box12112_23_gram341_left_eq box12112_23_gram341_right_eq box12112_23_gram342_checked box12112_23_gram343_checked

def box12112_23_gram337 : Tree 12 := .split 1 0x6032 2 8 (-128517674419538) box12112_23_gram338 box12112_23_gram341
private theorem box12112_23_gram337_checked : box12112_23_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram337_run box12112_23_gram337_left_eq box12112_23_gram337_right_eq box12112_23_gram338_checked box12112_23_gram341_checked

private def box12112_23_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram336_right.bind (run row12112Orientation.signs 3 0xb26390626032))).map Grid.toRows)
private def box12112_23_gram344_run0 : Option (Grid 12) := box12112_23_gram344_run0Rows.map Grid.ofRows
private theorem box12112_23_gram344_run0_eq : (box12112_23_gram336_right.bind (run row12112Orientation.signs 3 0xb26390626032)) = box12112_23_gram344_run0 := by decide +kernel

private theorem box12112_23_gram344_run : box12112_23_gram336_right.bind (run row12112Orientation.signs 3 0xb26390626032) = box12112_23_gram344_run0 :=
  box12112_23_gram344_run0_eq

private def box12112_23_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram344_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram344_left : Option (Grid 12) := box12112_23_gram344_leftRows.map Grid.ofRows
private theorem box12112_23_gram344_left_eq : splitChild? row12112Orientation.signs box12112_23_gram344_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram344_left := by decide +kernel

private def box12112_23_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram344_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram344_right : Option (Grid 12) := box12112_23_gram344_rightRows.map Grid.ofRows
private theorem box12112_23_gram344_right_eq : splitChild? row12112Orientation.signs box12112_23_gram344_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram344_right := by decide +kernel

private def box12112_23_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram344_left.bind (run row12112Orientation.signs 32 0x72859183b2637063b3729362b263b3727521b263b3727132927172859183b263b37293627521b263b372b263b3727132b263b3727285b263b37275217285b263b372713275217285752172857521768372837183815286328132))).map Grid.toRows)
private def box12112_23_gram345_run0 : Option (Grid 12) := box12112_23_gram345_run0Rows.map Grid.ofRows
private theorem box12112_23_gram345_run0_eq : (box12112_23_gram344_left.bind (run row12112Orientation.signs 32 0x72859183b2637063b3729362b263b3727521b263b3727132927172859183b263b37293627521b263b372b263b3727132b263b3727285b263b37275217285b263b372713275217285752172857521768372837183815286328132)) = box12112_23_gram345_run0 := by decide +kernel

private def box12112_23_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram345_run0.bind (run row12112Orientation.signs 13 0x72859183b2637063b3729362b263b3727521b263b37271329271))).map Grid.toRows)
private def box12112_23_gram345_run32 : Option (Grid 12) := box12112_23_gram345_run32Rows.map Grid.ofRows
private theorem box12112_23_gram345_run32_eq : (box12112_23_gram345_run0.bind (run row12112Orientation.signs 13 0x72859183b2637063b3729362b263b3727521b263b37271329271)) = box12112_23_gram345_run32 := by decide +kernel

private theorem box12112_23_gram345_run : box12112_23_gram344_left.bind (run row12112Orientation.signs 45 0x72859183b2637063b3729362b263b3727521b263b3727132927172859183b263b37293627521b263b372b263b3727132b263b3727285b263b37275217285b263b372713275217285752172857521768372837183815286328132) = box12112_23_gram345_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x72859183b2637063b3729362b263b3727521b263b3727132927172859183b263b37293627521b263b372b263b3727132b263b3727285b263b37275217285b263b372713275217285752172857521768372837183815286328132 box12112_23_gram345_run0_eq (box12112_23_gram345_run32_eq)

private def box12112_23_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram345_run32 0 0 2 3 (58384166913199) false).map Grid.toRows)
private def box12112_23_gram345_left : Option (Grid 12) := box12112_23_gram345_leftRows.map Grid.ofRows
private theorem box12112_23_gram345_left_eq : splitChild? row12112Orientation.signs box12112_23_gram345_run32 0 0 2 3 (58384166913199) false = box12112_23_gram345_left := by decide +kernel

private def box12112_23_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram345_run32 0 0 2 3 (58384166913199) true).map Grid.toRows)
private def box12112_23_gram345_right : Option (Grid 12) := box12112_23_gram345_rightRows.map Grid.ofRows
private theorem box12112_23_gram345_right_eq : splitChild? row12112Orientation.signs box12112_23_gram345_run32 0 0 2 3 (58384166913199) true = box12112_23_gram345_right := by decide +kernel

private def box12112_23_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram345_left.bind (run row12112Orientation.signs 15 0xb172713272b1b1a5a19472839183b563b263b37293626532b13251322130))).map Grid.toRows)
private def box12112_23_gram346_run0 : Option (Grid 12) := box12112_23_gram346_run0Rows.map Grid.ofRows
private theorem box12112_23_gram346_run0_eq : (box12112_23_gram345_left.bind (run row12112Orientation.signs 15 0xb172713272b1b1a5a19472839183b563b263b37293626532b13251322130)) = box12112_23_gram346_run0 := by decide +kernel

private theorem box12112_23_gram346_run : box12112_23_gram345_left.bind (run row12112Orientation.signs 15 0xb172713272b1b1a5a19472839183b563b263b37293626532b13251322130) = box12112_23_gram346_run0 :=
  box12112_23_gram346_run0_eq

def box12112_23_gram346 : Tree 12 := .close 15 0xb172713272b1b1a5a19472839183b563b263b37293626532b13251322130
private theorem box12112_23_gram346_checked : box12112_23_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram345_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram346_run (by decide +kernel)

private def box12112_23_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram345_right.bind (run row12112Orientation.signs 32 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b1927190717521b32186909286b1a57285a194728391837183b563b2637063b37293629062865281528052863276326532b13281325132603250329271907175212130))).map Grid.toRows)
private def box12112_23_gram347_run0 : Option (Grid 12) := box12112_23_gram347_run0Rows.map Grid.ofRows
private theorem box12112_23_gram347_run0_eq : (box12112_23_gram345_right.bind (run row12112Orientation.signs 32 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b1927190717521b32186909286b1a57285a194728391837183b563b2637063b37293629062865281528052863276326532b13281325132603250329271907175212130)) = box12112_23_gram347_run0 := by decide +kernel

private def box12112_23_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram347_run0.bind (run row12112Orientation.signs 20 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b19271))).map Grid.toRows)
private def box12112_23_gram347_run32 : Option (Grid 12) := box12112_23_gram347_run32Rows.map Grid.ofRows
private theorem box12112_23_gram347_run32_eq : (box12112_23_gram347_run0.bind (run row12112Orientation.signs 20 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b19271)) = box12112_23_gram347_run32 := by decide +kernel

private theorem box12112_23_gram347_run : box12112_23_gram345_right.bind (run row12112Orientation.signs 52 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b1927190717521b32186909286b1a57285a194728391837183b563b2637063b37293629062865281528052863276326532b13281325132603250329271907175212130) = box12112_23_gram347_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b1927190717521b32186909286b1a57285a194728391837183b563b2637063b37293629062865281528052863276326532b13281325132603250329271907175212130 box12112_23_gram347_run0_eq (box12112_23_gram347_run32_eq)

def box12112_23_gram347 : Tree 12 := .close 52 0x98628652653292715321869051ba9286b1a572859183b563b372b17293629062a1527132a2b1927190717521b32186909286b1a57285a194728391837183b563b2637063b37293629062865281528052863276326532b13281325132603250329271907175212130
private theorem box12112_23_gram347_checked : box12112_23_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram345_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram347_run (by decide +kernel)

def box12112_23_gram345 : Tree 12 := .split 45 0x72859183b2637063b3729362b263b3727521b263b3727132927172859183b263b37293627521b263b372b263b3727132b263b3727285b263b37275217285b263b372713275217285752172857521768372837183815286328132 2 3 (58384166913199) box12112_23_gram346 box12112_23_gram347
private theorem box12112_23_gram345_checked : box12112_23_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram344_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram345_run box12112_23_gram345_left_eq box12112_23_gram345_right_eq box12112_23_gram346_checked box12112_23_gram347_checked

private def box12112_23_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram344_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132a2b1b1a5a1949183b563b263b3729362a152b1329271a2859183b263b3729362a8b5b873b563b263b3728132b263b37265327132513272835382))).map Grid.toRows)
private def box12112_23_gram348_run0 : Option (Grid 12) := box12112_23_gram348_run0Rows.map Grid.ofRows
private theorem box12112_23_gram348_run0_eq : (box12112_23_gram344_right.bind (run row12112Orientation.signs 32 0xb1a5a1949183815251baa152b132a2b1b1a5a1949183b563b263b3729362a152b1329271a2859183b263b3729362a8b5b873b563b263b3728132b263b37265327132513272835382)) = box12112_23_gram348_run0 := by decide +kernel

private def box12112_23_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram348_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491838152))).map Grid.toRows)
private def box12112_23_gram348_run32 : Option (Grid 12) := box12112_23_gram348_run32Rows.map Grid.ofRows
private theorem box12112_23_gram348_run32_eq : (box12112_23_gram348_run0.bind (run row12112Orientation.signs 4 0xb1a5a19491838152)) = box12112_23_gram348_run32 := by decide +kernel

private theorem box12112_23_gram348_run : box12112_23_gram344_right.bind (run row12112Orientation.signs 36 0xb1a5a1949183815251baa152b132a2b1b1a5a1949183b563b263b3729362a152b1329271a2859183b263b3729362a8b5b873b563b263b3728132b263b37265327132513272835382) = box12112_23_gram348_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a5a1949183815251baa152b132a2b1b1a5a1949183b563b263b3729362a152b1329271a2859183b263b3729362a8b5b873b563b263b3728132b263b37265327132513272835382 box12112_23_gram348_run0_eq (box12112_23_gram348_run32_eq)

def box12112_23_gram348 : Tree 12 := .close 36 0xb1a5a1949183815251baa152b132a2b1b1a5a1949183b563b263b3729362a152b1329271a2859183b263b3729362a8b5b873b563b263b3728132b263b37265327132513272835382
private theorem box12112_23_gram348_checked : box12112_23_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram344_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram348_run (by decide +kernel)

def box12112_23_gram344 : Tree 12 := .split 3 0xb26390626032 2 8 (-128517674419538) box12112_23_gram345 box12112_23_gram348
private theorem box12112_23_gram344_checked : box12112_23_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram344_run box12112_23_gram344_left_eq box12112_23_gram344_right_eq box12112_23_gram345_checked box12112_23_gram348_checked

def box12112_23_gram336 : Tree 12 := .split 10 0x7285927175217285b16275217283513250322130 3 6 (7006116209494) box12112_23_gram337 box12112_23_gram344
private theorem box12112_23_gram336_checked : box12112_23_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram336_run box12112_23_gram336_left_eq box12112_23_gram336_right_eq box12112_23_gram337_checked box12112_23_gram344_checked

private def box12112_23_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram335_right.bind (run row12112Orientation.signs 8 0x72859271752172838632813251322130))).map Grid.toRows)
private def box12112_23_gram349_run0 : Option (Grid 12) := box12112_23_gram349_run0Rows.map Grid.ofRows
private theorem box12112_23_gram349_run0_eq : (box12112_23_gram335_right.bind (run row12112Orientation.signs 8 0x72859271752172838632813251322130)) = box12112_23_gram349_run0 := by decide +kernel

private theorem box12112_23_gram349_run : box12112_23_gram335_right.bind (run row12112Orientation.signs 8 0x72859271752172838632813251322130) = box12112_23_gram349_run0 :=
  box12112_23_gram349_run0_eq

private def box12112_23_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram349_run0 0 0 3 6 (7006116209494) false).map Grid.toRows)
private def box12112_23_gram349_left : Option (Grid 12) := box12112_23_gram349_leftRows.map Grid.ofRows
private theorem box12112_23_gram349_left_eq : splitChild? row12112Orientation.signs box12112_23_gram349_run0 0 0 3 6 (7006116209494) false = box12112_23_gram349_left := by decide +kernel

private def box12112_23_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram349_run0 0 0 3 6 (7006116209494) true).map Grid.toRows)
private def box12112_23_gram349_right : Option (Grid 12) := box12112_23_gram349_rightRows.map Grid.ofRows
private theorem box12112_23_gram349_right_eq : splitChild? row12112Orientation.signs box12112_23_gram349_run0 0 0 3 6 (7006116209494) true = box12112_23_gram349_right := by decide +kernel

private def box12112_23_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram349_left.bind (run row12112Orientation.signs 9 0x706392717683918386739362906286326032))).map Grid.toRows)
private def box12112_23_gram350_run0 : Option (Grid 12) := box12112_23_gram350_run0Rows.map Grid.ofRows
private theorem box12112_23_gram350_run0_eq : (box12112_23_gram349_left.bind (run row12112Orientation.signs 9 0x706392717683918386739362906286326032)) = box12112_23_gram350_run0 := by decide +kernel

private theorem box12112_23_gram350_run : box12112_23_gram349_left.bind (run row12112Orientation.signs 9 0x706392717683918386739362906286326032) = box12112_23_gram350_run0 :=
  box12112_23_gram350_run0_eq

private def box12112_23_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram350_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram350_left : Option (Grid 12) := box12112_23_gram350_leftRows.map Grid.ofRows
private theorem box12112_23_gram350_left_eq : splitChild? row12112Orientation.signs box12112_23_gram350_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram350_left := by decide +kernel

private def box12112_23_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram350_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram350_right : Option (Grid 12) := box12112_23_gram350_rightRows.map Grid.ofRows
private theorem box12112_23_gram350_right_eq : splitChild? row12112Orientation.signs box12112_23_gram350_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram350_right := by decide +kernel

private def box12112_23_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram350_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_23_gram351_run0 : Option (Grid 12) := box12112_23_gram351_run0Rows.map Grid.ofRows
private theorem box12112_23_gram351_run0_eq : (box12112_23_gram350_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_23_gram351_run0 := by decide +kernel

private theorem box12112_23_gram351_run : box12112_23_gram350_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_23_gram351_run0 :=
  box12112_23_gram351_run0_eq

def box12112_23_gram351 : Tree 12 := .close 3 0x829692868632
private theorem box12112_23_gram351_checked : box12112_23_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram350_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram351_run (by decide +kernel)

private def box12112_23_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram350_right.bind (run row12112Orientation.signs 7 0x9071728575219183718381528132))).map Grid.toRows)
private def box12112_23_gram352_run0 : Option (Grid 12) := box12112_23_gram352_run0Rows.map Grid.ofRows
private theorem box12112_23_gram352_run0_eq : (box12112_23_gram350_right.bind (run row12112Orientation.signs 7 0x9071728575219183718381528132)) = box12112_23_gram352_run0 := by decide +kernel

private theorem box12112_23_gram352_run : box12112_23_gram350_right.bind (run row12112Orientation.signs 7 0x9071728575219183718381528132) = box12112_23_gram352_run0 :=
  box12112_23_gram352_run0_eq

private def box12112_23_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram352_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram352_left : Option (Grid 12) := box12112_23_gram352_leftRows.map Grid.ofRows
private theorem box12112_23_gram352_left_eq : splitChild? row12112Orientation.signs box12112_23_gram352_run0 0 0 2 3 (71321104277495) false = box12112_23_gram352_left := by decide +kernel

private def box12112_23_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram352_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram352_right : Option (Grid 12) := box12112_23_gram352_rightRows.map Grid.ofRows
private theorem box12112_23_gram352_right_eq : splitChild? row12112Orientation.signs box12112_23_gram352_run0 0 0 2 3 (71321104277495) true = box12112_23_gram352_right := by decide +kernel

private def box12112_23_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram352_left.bind (run row12112Orientation.signs 21 0x631061988196869291729271928691838163713286907283936290628052863281326132603250322130))).map Grid.toRows)
private def box12112_23_gram353_run0 : Option (Grid 12) := box12112_23_gram353_run0Rows.map Grid.ofRows
private theorem box12112_23_gram353_run0_eq : (box12112_23_gram352_left.bind (run row12112Orientation.signs 21 0x631061988196869291729271928691838163713286907283936290628052863281326132603250322130)) = box12112_23_gram353_run0 := by decide +kernel

private theorem box12112_23_gram353_run : box12112_23_gram352_left.bind (run row12112Orientation.signs 21 0x631061988196869291729271928691838163713286907283936290628052863281326132603250322130) = box12112_23_gram353_run0 :=
  box12112_23_gram353_run0_eq

def box12112_23_gram353 : Tree 12 := .close 21 0x631061988196869291729271928691838163713286907283936290628052863281326132603250322130
private theorem box12112_23_gram353_checked : box12112_23_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram353_run (by decide +kernel)

private def box12112_23_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram352_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_23_gram354_run0 : Option (Grid 12) := box12112_23_gram354_run0Rows.map Grid.ofRows
private theorem box12112_23_gram354_run0_eq : (box12112_23_gram352_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_23_gram354_run0 := by decide +kernel

private theorem box12112_23_gram354_run : box12112_23_gram352_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_23_gram354_run0 :=
  box12112_23_gram354_run0_eq

def box12112_23_gram354 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_23_gram354_checked : box12112_23_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram352_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram354_run (by decide +kernel)

def box12112_23_gram352 : Tree 12 := .split 7 0x9071728575219183718381528132 2 3 (71321104277495) box12112_23_gram353 box12112_23_gram354
private theorem box12112_23_gram352_checked : box12112_23_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram352_run box12112_23_gram352_left_eq box12112_23_gram352_right_eq box12112_23_gram353_checked box12112_23_gram354_checked

def box12112_23_gram350 : Tree 12 := .split 9 0x706392717683918386739362906286326032 2 8 (-128517674419538) box12112_23_gram351 box12112_23_gram352
private theorem box12112_23_gram350_checked : box12112_23_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram350_run box12112_23_gram350_left_eq box12112_23_gram350_right_eq box12112_23_gram351_checked box12112_23_gram352_checked

private def box12112_23_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram349_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_23_gram355_run0 : Option (Grid 12) := box12112_23_gram355_run0Rows.map Grid.ofRows
private theorem box12112_23_gram355_run0_eq : (box12112_23_gram349_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_23_gram355_run0 := by decide +kernel

private theorem box12112_23_gram355_run : box12112_23_gram349_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_23_gram355_run0 :=
  box12112_23_gram355_run0_eq

private def box12112_23_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram355_run0 0 0 2 8 (-128517674419538) false).map Grid.toRows)
private def box12112_23_gram355_left : Option (Grid 12) := box12112_23_gram355_leftRows.map Grid.ofRows
private theorem box12112_23_gram355_left_eq : splitChild? row12112Orientation.signs box12112_23_gram355_run0 0 0 2 8 (-128517674419538) false = box12112_23_gram355_left := by decide +kernel

private def box12112_23_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram355_run0 0 0 2 8 (-128517674419538) true).map Grid.toRows)
private def box12112_23_gram355_right : Option (Grid 12) := box12112_23_gram355_rightRows.map Grid.ofRows
private theorem box12112_23_gram355_right_eq : splitChild? row12112Orientation.signs box12112_23_gram355_run0 0 0 2 8 (-128517674419538) true = box12112_23_gram355_right := by decide +kernel

private def box12112_23_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram355_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_23_gram356_run0 : Option (Grid 12) := box12112_23_gram356_run0Rows.map Grid.ofRows
private theorem box12112_23_gram356_run0_eq : (box12112_23_gram355_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_23_gram356_run0 := by decide +kernel

private theorem box12112_23_gram356_run : box12112_23_gram355_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_23_gram356_run0 :=
  box12112_23_gram356_run0_eq

def box12112_23_gram356 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_23_gram356_checked : box12112_23_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram355_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram356_run (by decide +kernel)

private def box12112_23_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram355_right.bind (run row12112Orientation.signs 2 0x72857521))).map Grid.toRows)
private def box12112_23_gram357_run0 : Option (Grid 12) := box12112_23_gram357_run0Rows.map Grid.ofRows
private theorem box12112_23_gram357_run0_eq : (box12112_23_gram355_right.bind (run row12112Orientation.signs 2 0x72857521)) = box12112_23_gram357_run0 := by decide +kernel

private theorem box12112_23_gram357_run : box12112_23_gram355_right.bind (run row12112Orientation.signs 2 0x72857521) = box12112_23_gram357_run0 :=
  box12112_23_gram357_run0_eq

private def box12112_23_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram357_run0 0 0 2 3 (71321104277495) false).map Grid.toRows)
private def box12112_23_gram357_left : Option (Grid 12) := box12112_23_gram357_leftRows.map Grid.ofRows
private theorem box12112_23_gram357_left_eq : splitChild? row12112Orientation.signs box12112_23_gram357_run0 0 0 2 3 (71321104277495) false = box12112_23_gram357_left := by decide +kernel

private def box12112_23_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram357_run0 0 0 2 3 (71321104277495) true).map Grid.toRows)
private def box12112_23_gram357_right : Option (Grid 12) := box12112_23_gram357_rightRows.map Grid.ofRows
private theorem box12112_23_gram357_right_eq : splitChild? row12112Orientation.signs box12112_23_gram357_run0 0 0 2 3 (71321104277495) true = box12112_23_gram357_right := by decide +kernel

private def box12112_23_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram357_left.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362906284914031432192868173b2634253b372713243919271546186904210728391837183b2635382936290628152805265328132613251326032503292712130))).map Grid.toRows)
private def box12112_23_gram358_run0 : Option (Grid 12) := box12112_23_gram358_run0Rows.map Grid.ofRows
private theorem box12112_23_gram358_run0_eq : (box12112_23_gram357_left.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362906284914031432192868173b2634253b372713243919271546186904210728391837183b2635382936290628152805265328132613251326032503292712130)) = box12112_23_gram358_run0 := by decide +kernel

private def box12112_23_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram358_run0.bind (run row12112Orientation.signs 18 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362))).map Grid.toRows)
private def box12112_23_gram358_run32 : Option (Grid 12) := box12112_23_gram358_run32Rows.map Grid.ofRows
private theorem box12112_23_gram358_run32_eq : (box12112_23_gram358_run0.bind (run row12112Orientation.signs 18 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362)) = box12112_23_gram358_run32 := by decide +kernel

private theorem box12112_23_gram358_run : box12112_23_gram357_left.bind (run row12112Orientation.signs 50 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362906284914031432192868173b2634253b372713243919271546186904210728391837183b2635382936290628152805265328132613251326032503292712130) = box12112_23_gram358_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362906284914031432192868173b2634253b372713243919271546186904210728391837183b2635382936290628152805265328132613251326032503292712130 box12112_23_gram358_run0_eq (box12112_23_gram358_run32_eq)

def box12112_23_gram358 : Tree 12 := .close 50 0x42b3b263426343b2b372b43264916481436186906430431042109183b2634063b3729362906284914031432192868173b2634253b372713243919271546186904210728391837183b2635382936290628152805265328132613251326032503292712130
private theorem box12112_23_gram358_checked : box12112_23_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram358_run (by decide +kernel)

private def box12112_23_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram357_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130))).map Grid.toRows)
private def box12112_23_gram359_run0 : Option (Grid 12) := box12112_23_gram359_run0Rows.map Grid.ofRows
private theorem box12112_23_gram359_run0_eq : (box12112_23_gram357_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130)) = box12112_23_gram359_run0 := by decide +kernel

private theorem box12112_23_gram359_run : box12112_23_gram357_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130) = box12112_23_gram359_run0 :=
  box12112_23_gram359_run0_eq

def box12112_23_gram359 : Tree 12 := .close 12 0x819681939183869293629271928672838632813261322130
private theorem box12112_23_gram359_checked : box12112_23_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram359_run (by decide +kernel)

def box12112_23_gram357 : Tree 12 := .split 2 0x72857521 2 3 (71321104277495) box12112_23_gram358 box12112_23_gram359
private theorem box12112_23_gram357_checked : box12112_23_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram355_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram357_run box12112_23_gram357_left_eq box12112_23_gram357_right_eq box12112_23_gram358_checked box12112_23_gram359_checked

def box12112_23_gram355 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-128517674419538) box12112_23_gram356 box12112_23_gram357
private theorem box12112_23_gram355_checked : box12112_23_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram355_run box12112_23_gram355_left_eq box12112_23_gram355_right_eq box12112_23_gram356_checked box12112_23_gram357_checked

def box12112_23_gram349 : Tree 12 := .split 8 0x72859271752172838632813251322130 3 6 (7006116209494) box12112_23_gram350 box12112_23_gram355
private theorem box12112_23_gram349_checked : box12112_23_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram349_run box12112_23_gram349_left_eq box12112_23_gram349_right_eq box12112_23_gram350_checked box12112_23_gram355_checked

def box12112_23_gram335 : Tree 12 := .split 0 0x0 2 3 (64852635595347) box12112_23_gram336 box12112_23_gram349
private theorem box12112_23_gram335_checked : box12112_23_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram335_run box12112_23_gram335_left_eq box12112_23_gram335_right_eq box12112_23_gram336_checked box12112_23_gram349_checked

def box12112_23_gram329 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-139903880076991) box12112_23_gram330 box12112_23_gram335
private theorem box12112_23_gram329_checked : box12112_23_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram311_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram329_run box12112_23_gram329_left_eq box12112_23_gram329_right_eq box12112_23_gram330_checked box12112_23_gram335_checked

def box12112_23_gram311 : Tree 12 := .split 2 0x72832130 3 6 (-4830060132401) box12112_23_gram312 box12112_23_gram329
theorem box12112_23_gram311_checked : box12112_23_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram311_run box12112_23_gram311_left_eq box12112_23_gram311_right_eq box12112_23_gram312_checked box12112_23_gram329_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
