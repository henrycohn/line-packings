module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Box11.Bounds

/-! # Gram checks for row 9611 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box9611_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram0_left.bind (run row9611Orientation.signs 10 0x8143431040314310403143104031431093414031))).map Grid.toRows)
private def box9611_11_gram1_run0 : Option (Grid 12) := box9611_11_gram1_run0Rows.map Grid.ofRows
private theorem box9611_11_gram1_run0_eq : (box9611_11_gram0_left.bind (run row9611Orientation.signs 10 0x8143431040314310403143104031431093414031)) = box9611_11_gram1_run0 := by decide +kernel

private theorem box9611_11_gram1_run : box9611_11_gram0_left.bind (run row9611Orientation.signs 10 0x8143431040314310403143104031431093414031) = box9611_11_gram1_run0 :=
  box9611_11_gram1_run0_eq

private def box9611_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram1_run0 0 0 1 8 (154316695378488) false).map Grid.toRows)
private def box9611_11_gram1_left : Option (Grid 12) := box9611_11_gram1_leftRows.map Grid.ofRows
private theorem box9611_11_gram1_left_eq : splitChild? row9611Orientation.signs box9611_11_gram1_run0 0 0 1 8 (154316695378488) false = box9611_11_gram1_left := by decide +kernel

private def box9611_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram1_run0 0 0 1 8 (154316695378488) true).map Grid.toRows)
private def box9611_11_gram1_right : Option (Grid 12) := box9611_11_gram1_rightRows.map Grid.ofRows
private theorem box9611_11_gram1_right_eq : splitChild? row9611Orientation.signs box9611_11_gram1_run0 0 0 1 8 (154316695378488) true = box9611_11_gram1_right := by decide +kernel

private def box9611_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram1_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381))).map Grid.toRows)
private def box9611_11_gram2_run0 : Option (Grid 12) := box9611_11_gram2_run0Rows.map Grid.ofRows
private theorem box9611_11_gram2_run0_eq : (box9611_11_gram1_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381)) = box9611_11_gram2_run0 := by decide +kernel

private theorem box9611_11_gram2_run : box9611_11_gram1_left.bind (run row9611Orientation.signs 8 0x43104086608460328041403132404381) = box9611_11_gram2_run0 :=
  box9611_11_gram2_run0_eq

def box9611_11_gram2 : Tree 12 := .close 8 0x43104086608460328041403132404381
private theorem box9611_11_gram2_checked : box9611_11_gram2.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram2_run (by decide +kernel)

private def box9611_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram1_right.bind (run row9611Orientation.signs 2 0x43616184))).map Grid.toRows)
private def box9611_11_gram3_run0 : Option (Grid 12) := box9611_11_gram3_run0Rows.map Grid.ofRows
private theorem box9611_11_gram3_run0_eq : (box9611_11_gram1_right.bind (run row9611Orientation.signs 2 0x43616184)) = box9611_11_gram3_run0 := by decide +kernel

private theorem box9611_11_gram3_run : box9611_11_gram1_right.bind (run row9611Orientation.signs 2 0x43616184) = box9611_11_gram3_run0 :=
  box9611_11_gram3_run0_eq

private def box9611_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram3_run0 0 0 1 9 (77740127095028) false).map Grid.toRows)
private def box9611_11_gram3_left : Option (Grid 12) := box9611_11_gram3_leftRows.map Grid.ofRows
private theorem box9611_11_gram3_left_eq : splitChild? row9611Orientation.signs box9611_11_gram3_run0 0 0 1 9 (77740127095028) false = box9611_11_gram3_left := by decide +kernel

private def box9611_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram3_run0 0 0 1 9 (77740127095028) true).map Grid.toRows)
private def box9611_11_gram3_right : Option (Grid 12) := box9611_11_gram3_rightRows.map Grid.ofRows
private theorem box9611_11_gram3_right_eq : splitChild? row9611Orientation.signs box9611_11_gram3_run0 0 0 1 9 (77740127095028) true = box9611_11_gram3_right := by decide +kernel

private def box9611_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram3_left.bind (run row9611Orientation.signs 2 0x40312140))).map Grid.toRows)
private def box9611_11_gram4_run0 : Option (Grid 12) := box9611_11_gram4_run0Rows.map Grid.ofRows
private theorem box9611_11_gram4_run0_eq : (box9611_11_gram3_left.bind (run row9611Orientation.signs 2 0x40312140)) = box9611_11_gram4_run0 := by decide +kernel

private theorem box9611_11_gram4_run : box9611_11_gram3_left.bind (run row9611Orientation.signs 2 0x40312140) = box9611_11_gram4_run0 :=
  box9611_11_gram4_run0_eq

private def box9611_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram4_run0 0 0 1 8 (182007776513963) false).map Grid.toRows)
private def box9611_11_gram4_left : Option (Grid 12) := box9611_11_gram4_leftRows.map Grid.ofRows
private theorem box9611_11_gram4_left_eq : splitChild? row9611Orientation.signs box9611_11_gram4_run0 0 0 1 8 (182007776513963) false = box9611_11_gram4_left := by decide +kernel

private def box9611_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram4_run0 0 0 1 8 (182007776513963) true).map Grid.toRows)
private def box9611_11_gram4_right : Option (Grid 12) := box9611_11_gram4_rightRows.map Grid.ofRows
private theorem box9611_11_gram4_right_eq : splitChild? row9611Orientation.signs box9611_11_gram4_run0 0 0 1 8 (182007776513963) true = box9611_11_gram4_right := by decide +kernel

private def box9611_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram4_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381))).map Grid.toRows)
private def box9611_11_gram5_run0 : Option (Grid 12) := box9611_11_gram5_run0Rows.map Grid.ofRows
private theorem box9611_11_gram5_run0_eq : (box9611_11_gram4_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381)) = box9611_11_gram5_run0 := by decide +kernel

private theorem box9611_11_gram5_run : box9611_11_gram4_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381) = box9611_11_gram5_run0 :=
  box9611_11_gram5_run0_eq

def box9611_11_gram5 : Tree 12 := .close 17 0x20616031632121602130321021636032603121306320321021636031324061844381
private theorem box9611_11_gram5_checked : box9611_11_gram5.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram5_run (by decide +kernel)

private def box9611_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram4_right.bind (run row9611Orientation.signs 13 0x6032403187614361b061763160313240b198b186618443818031))).map Grid.toRows)
private def box9611_11_gram6_run0 : Option (Grid 12) := box9611_11_gram6_run0Rows.map Grid.ofRows
private theorem box9611_11_gram6_run0_eq : (box9611_11_gram4_right.bind (run row9611Orientation.signs 13 0x6032403187614361b061763160313240b198b186618443818031)) = box9611_11_gram6_run0 := by decide +kernel

private theorem box9611_11_gram6_run : box9611_11_gram4_right.bind (run row9611Orientation.signs 13 0x6032403187614361b061763160313240b198b186618443818031) = box9611_11_gram6_run0 :=
  box9611_11_gram6_run0_eq

private def box9611_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram6_run0 0 0 1 9 (55747005335960) false).map Grid.toRows)
private def box9611_11_gram6_left : Option (Grid 12) := box9611_11_gram6_leftRows.map Grid.ofRows
private theorem box9611_11_gram6_left_eq : splitChild? row9611Orientation.signs box9611_11_gram6_run0 0 0 1 9 (55747005335960) false = box9611_11_gram6_left := by decide +kernel

private def box9611_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram6_run0 0 0 1 9 (55747005335960) true).map Grid.toRows)
private def box9611_11_gram6_right : Option (Grid 12) := box9611_11_gram6_rightRows.map Grid.ofRows
private theorem box9611_11_gram6_right_eq : splitChild? row9611Orientation.signs box9611_11_gram6_run0 0 0 1 9 (55747005335960) true = box9611_11_gram6_right := by decide +kernel

private def box9611_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram6_left.bind (run row9611Orientation.signs 32 0x90319310903193b7b376b371b13076b9b376b3719761b13076b9b3719761b13076b9b376b371976176b9976176b99761931076b9b0989081976190b8b198b09890b69864978196419041))).map Grid.toRows)
private def box9611_11_gram7_run0 : Option (Grid 12) := box9611_11_gram7_run0Rows.map Grid.ofRows
private theorem box9611_11_gram7_run0_eq : (box9611_11_gram6_left.bind (run row9611Orientation.signs 32 0x90319310903193b7b376b371b13076b9b376b3719761b13076b9b3719761b13076b9b376b371976176b9976176b99761931076b9b0989081976190b8b198b09890b69864978196419041)) = box9611_11_gram7_run0 := by decide +kernel

private def box9611_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram7_run0.bind (run row9611Orientation.signs 5 0x90319310903193b7b376))).map Grid.toRows)
private def box9611_11_gram7_run32 : Option (Grid 12) := box9611_11_gram7_run32Rows.map Grid.ofRows
private theorem box9611_11_gram7_run32_eq : (box9611_11_gram7_run0.bind (run row9611Orientation.signs 5 0x90319310903193b7b376)) = box9611_11_gram7_run32 := by decide +kernel

private theorem box9611_11_gram7_run : box9611_11_gram6_left.bind (run row9611Orientation.signs 37 0x90319310903193b7b376b371b13076b9b376b3719761b13076b9b3719761b13076b9b376b371976176b9976176b99761931076b9b0989081976190b8b198b09890b69864978196419041) = box9611_11_gram7_run32 :=
  run_from_eq row9611Orientation.signs 32 5 0x90319310903193b7b376b371b13076b9b376b3719761b13076b9b3719761b13076b9b376b371976176b9976176b99761931076b9b0989081976190b8b198b09890b69864978196419041 box9611_11_gram7_run0_eq (box9611_11_gram7_run32_eq)

private def box9611_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram7_run32 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram7_left : Option (Grid 12) := box9611_11_gram7_leftRows.map Grid.ofRows
private theorem box9611_11_gram7_left_eq : splitChild? row9611Orientation.signs box9611_11_gram7_run32 0 0 1 8 (195853317081701) false = box9611_11_gram7_left := by decide +kernel

private def box9611_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram7_run32 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram7_right : Option (Grid 12) := box9611_11_gram7_rightRows.map Grid.ofRows
private theorem box9611_11_gram7_right_eq : splitChild? row9611Orientation.signs box9611_11_gram7_run32 0 0 1 8 (195853317081701) true = box9611_11_gram7_right := by decide +kernel

private def box9611_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram7_left.bind (run row9611Orientation.signs 9 0x60b990b89684608480919081408180319810))).map Grid.toRows)
private def box9611_11_gram8_run0 : Option (Grid 12) := box9611_11_gram8_run0Rows.map Grid.ofRows
private theorem box9611_11_gram8_run0_eq : (box9611_11_gram7_left.bind (run row9611Orientation.signs 9 0x60b990b89684608480919081408180319810)) = box9611_11_gram8_run0 := by decide +kernel

private theorem box9611_11_gram8_run : box9611_11_gram7_left.bind (run row9611Orientation.signs 9 0x60b990b89684608480919081408180319810) = box9611_11_gram8_run0 :=
  box9611_11_gram8_run0_eq

def box9611_11_gram8 : Tree 12 := .close 9 0x60b990b89684608480919081408180319810
private theorem box9611_11_gram8_checked : box9611_11_gram8.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram8_run (by decide +kernel)

private def box9611_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram7_right.bind (run row9611Orientation.signs 10 0x93b7b39797b693b6b37676916381964193106184))).map Grid.toRows)
private def box9611_11_gram9_run0 : Option (Grid 12) := box9611_11_gram9_run0Rows.map Grid.ofRows
private theorem box9611_11_gram9_run0_eq : (box9611_11_gram7_right.bind (run row9611Orientation.signs 10 0x93b7b39797b693b6b37676916381964193106184)) = box9611_11_gram9_run0 := by decide +kernel

private theorem box9611_11_gram9_run : box9611_11_gram7_right.bind (run row9611Orientation.signs 10 0x93b7b39797b693b6b37676916381964193106184) = box9611_11_gram9_run0 :=
  box9611_11_gram9_run0_eq

def box9611_11_gram9 : Tree 12 := .close 10 0x93b7b39797b693b6b37676916381964193106184
private theorem box9611_11_gram9_checked : box9611_11_gram9.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram9_run (by decide +kernel)

def box9611_11_gram7 : Tree 12 := .split 37 0x90319310903193b7b376b371b13076b9b376b3719761b13076b9b3719761b13076b9b376b371976176b9976176b99761931076b9b0989081976190b8b198b09890b69864978196419041 1 8 (195853317081701) box9611_11_gram8 box9611_11_gram9
private theorem box9611_11_gram7_checked : box9611_11_gram7.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram7_run box9611_11_gram7_left_eq box9611_11_gram7_right_eq box9611_11_gram8_checked box9611_11_gram9_checked

private def box9611_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram6_right.bind (run row9611Orientation.signs 3 0x986496419041))).map Grid.toRows)
private def box9611_11_gram10_run0 : Option (Grid 12) := box9611_11_gram10_run0Rows.map Grid.ofRows
private theorem box9611_11_gram10_run0_eq : (box9611_11_gram6_right.bind (run row9611Orientation.signs 3 0x986496419041)) = box9611_11_gram10_run0 := by decide +kernel

private theorem box9611_11_gram10_run : box9611_11_gram6_right.bind (run row9611Orientation.signs 3 0x986496419041) = box9611_11_gram10_run0 :=
  box9611_11_gram10_run0_eq

private def box9611_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram10_run0 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram10_left : Option (Grid 12) := box9611_11_gram10_leftRows.map Grid.ofRows
private theorem box9611_11_gram10_left_eq : splitChild? row9611Orientation.signs box9611_11_gram10_run0 0 0 1 8 (195853317081701) false = box9611_11_gram10_left := by decide +kernel

private def box9611_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram10_run0 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram10_right : Option (Grid 12) := box9611_11_gram10_rightRows.map Grid.ofRows
private theorem box9611_11_gram10_right_eq : splitChild? row9611Orientation.signs box9611_11_gram10_run0 0 0 1 8 (195853317081701) true = box9611_11_gram10_right := by decide +kernel

private def box9611_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram10_left.bind (run row9611Orientation.signs 32 0x70949074976474637063749276917291768192719761436192417231603163212160964021309210321071837263216360328791876132616031403163212130321090b8b098986474837183216387916381876143619641324061847183879143819081408187618031))).map Grid.toRows)
private def box9611_11_gram11_run0 : Option (Grid 12) := box9611_11_gram11_run0Rows.map Grid.ofRows
private theorem box9611_11_gram11_run0_eq : (box9611_11_gram10_left.bind (run row9611Orientation.signs 32 0x70949074976474637063749276917291768192719761436192417231603163212160964021309210321071837263216360328791876132616031403163212130321090b8b098986474837183216387916381876143619641324061847183879143819081408187618031)) = box9611_11_gram11_run0 := by decide +kernel

private def box9611_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram11_run0.bind (run row9611Orientation.signs 21 0x709490749764746370637492769172917681927197614361924172316031632121609640213092103210))).map Grid.toRows)
private def box9611_11_gram11_run32 : Option (Grid 12) := box9611_11_gram11_run32Rows.map Grid.ofRows
private theorem box9611_11_gram11_run32_eq : (box9611_11_gram11_run0.bind (run row9611Orientation.signs 21 0x709490749764746370637492769172917681927197614361924172316031632121609640213092103210)) = box9611_11_gram11_run32 := by decide +kernel

private theorem box9611_11_gram11_run : box9611_11_gram10_left.bind (run row9611Orientation.signs 53 0x70949074976474637063749276917291768192719761436192417231603163212160964021309210321071837263216360328791876132616031403163212130321090b8b098986474837183216387916381876143619641324061847183879143819081408187618031) = box9611_11_gram11_run32 :=
  run_from_eq row9611Orientation.signs 32 21 0x70949074976474637063749276917291768192719761436192417231603163212160964021309210321071837263216360328791876132616031403163212130321090b8b098986474837183216387916381876143619641324061847183879143819081408187618031 box9611_11_gram11_run0_eq (box9611_11_gram11_run32_eq)

def box9611_11_gram11 : Tree 12 := .close 53 0x70949074976474637063749276917291768192719761436192417231603163212160964021309210321071837263216360328791876132616031403163212130321090b8b098986474837183216387916381876143619641324061847183879143819081408187618031
private theorem box9611_11_gram11_checked : box9611_11_gram11.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram11_run (by decide +kernel)

private def box9611_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram10_right.bind (run row9611Orientation.signs 32 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b992b671837083926372632163706387919761b2614031b4803240213076b9b198b098638498649364216363819761876143619641403132406184438190818031))).map Grid.toRows)
private def box9611_11_gram12_run0 : Option (Grid 12) := box9611_11_gram12_run0Rows.map Grid.ofRows
private theorem box9611_11_gram12_run0_eq : (box9611_11_gram10_right.bind (run row9611Orientation.signs 32 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b992b671837083926372632163706387919761b2614031b4803240213076b9b198b098638498649364216363819761876143619641403132406184438190818031)) = box9611_11_gram12_run0 := by decide +kernel

private def box9611_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram12_run0.bind (run row9611Orientation.signs 31 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b9))).map Grid.toRows)
private def box9611_11_gram12_run32 : Option (Grid 12) := box9611_11_gram12_run32Rows.map Grid.ofRows
private theorem box9611_11_gram12_run32_eq : (box9611_11_gram12_run0.bind (run row9611Orientation.signs 31 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b9)) = box9611_11_gram12_run32 := by decide +kernel

private theorem box9611_11_gram12_run : box9611_11_gram10_right.bind (run row9611Orientation.signs 63 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b992b671837083926372632163706387919761b2614031b4803240213076b9b198b098638498649364216363819761876143619641403132406184438190818031) = box9611_11_gram12_run32 :=
  run_from_eq row9611Orientation.signs 32 31 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b992b671837083926372632163706387919761b2614031b4803240213076b9b198b098638498649364216363819761876143619641403132406184438190818031 box9611_11_gram12_run0_eq (box9611_11_gram12_run32_eq)

def box9611_11_gram12 : Tree 12 := .close 63 0x317676946374617471647463716376437492769172919271746192b6b27671837632879172919671927197618761b2617240743072302130321076b974b992b671837083926372632163706387919761b2614031b4803240213076b9b198b098638498649364216363819761876143619641403132406184438190818031
private theorem box9611_11_gram12_checked : box9611_11_gram12.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram12_run (by decide +kernel)

def box9611_11_gram10 : Tree 12 := .split 3 0x986496419041 1 8 (195853317081701) box9611_11_gram11 box9611_11_gram12
private theorem box9611_11_gram10_checked : box9611_11_gram10.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram10_run box9611_11_gram10_left_eq box9611_11_gram10_right_eq box9611_11_gram11_checked box9611_11_gram12_checked

def box9611_11_gram6 : Tree 12 := .split 13 0x6032403187614361b061763160313240b198b186618443818031 1 9 (55747005335960) box9611_11_gram7 box9611_11_gram10
private theorem box9611_11_gram6_checked : box9611_11_gram6.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram6_run box9611_11_gram6_left_eq box9611_11_gram6_right_eq box9611_11_gram7_checked box9611_11_gram10_checked

def box9611_11_gram4 : Tree 12 := .split 2 0x40312140 1 8 (182007776513963) box9611_11_gram5 box9611_11_gram6
private theorem box9611_11_gram4_checked : box9611_11_gram4.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram4_run box9611_11_gram4_left_eq box9611_11_gram4_right_eq box9611_11_gram5_checked box9611_11_gram6_checked

private def box9611_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram3_right.bind (run row9611Orientation.signs 3 0x2140b1944031))).map Grid.toRows)
private def box9611_11_gram13_run0 : Option (Grid 12) := box9611_11_gram13_run0Rows.map Grid.ofRows
private theorem box9611_11_gram13_run0_eq : (box9611_11_gram3_right.bind (run row9611Orientation.signs 3 0x2140b1944031)) = box9611_11_gram13_run0 := by decide +kernel

private theorem box9611_11_gram13_run : box9611_11_gram3_right.bind (run row9611Orientation.signs 3 0x2140b1944031) = box9611_11_gram13_run0 :=
  box9611_11_gram13_run0_eq

private def box9611_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram13_run0 0 0 1 8 (182007776513963) false).map Grid.toRows)
private def box9611_11_gram13_left : Option (Grid 12) := box9611_11_gram13_leftRows.map Grid.ofRows
private theorem box9611_11_gram13_left_eq : splitChild? row9611Orientation.signs box9611_11_gram13_run0 0 0 1 8 (182007776513963) false = box9611_11_gram13_left := by decide +kernel

private def box9611_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram13_run0 0 0 1 8 (182007776513963) true).map Grid.toRows)
private def box9611_11_gram13_right : Option (Grid 12) := box9611_11_gram13_rightRows.map Grid.ofRows
private theorem box9611_11_gram13_right_eq : splitChild? row9611Orientation.signs box9611_11_gram13_run0 0 0 1 8 (182007776513963) true = box9611_11_gram13_right := by decide +kernel

private def box9611_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram13_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381))).map Grid.toRows)
private def box9611_11_gram14_run0 : Option (Grid 12) := box9611_11_gram14_run0Rows.map Grid.ofRows
private theorem box9611_11_gram14_run0_eq : (box9611_11_gram13_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381)) = box9611_11_gram14_run0 := by decide +kernel

private theorem box9611_11_gram14_run : box9611_11_gram13_left.bind (run row9611Orientation.signs 17 0x20616031632121602130321021636032603121306320321021636031324061844381) = box9611_11_gram14_run0 :=
  box9611_11_gram14_run0_eq

def box9611_11_gram14 : Tree 12 := .close 17 0x20616031632121602130321021636032603121306320321021636031324061844381
private theorem box9611_11_gram14_checked : box9611_11_gram14.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram14_run (by decide +kernel)

private def box9611_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram13_right.bind (run row9611Orientation.signs 5 0x32407631403161844381))).map Grid.toRows)
private def box9611_11_gram15_run0 : Option (Grid 12) := box9611_11_gram15_run0Rows.map Grid.ofRows
private theorem box9611_11_gram15_run0_eq : (box9611_11_gram13_right.bind (run row9611Orientation.signs 5 0x32407631403161844381)) = box9611_11_gram15_run0 := by decide +kernel

private theorem box9611_11_gram15_run : box9611_11_gram13_right.bind (run row9611Orientation.signs 5 0x32407631403161844381) = box9611_11_gram15_run0 :=
  box9611_11_gram15_run0_eq

private def box9611_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram15_run0 0 0 1 9 (99733248854096) false).map Grid.toRows)
private def box9611_11_gram15_left : Option (Grid 12) := box9611_11_gram15_leftRows.map Grid.ofRows
private theorem box9611_11_gram15_left_eq : splitChild? row9611Orientation.signs box9611_11_gram15_run0 0 0 1 9 (99733248854096) false = box9611_11_gram15_left := by decide +kernel

private def box9611_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram15_run0 0 0 1 9 (99733248854096) true).map Grid.toRows)
private def box9611_11_gram15_right : Option (Grid 12) := box9611_11_gram15_rightRows.map Grid.ofRows
private theorem box9611_11_gram15_right_eq : splitChild? row9611Orientation.signs box9611_11_gram15_run0 0 0 1 9 (99733248854096) true = box9611_11_gram15_right := by decide +kernel

private def box9611_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram15_left.bind (run row9611Orientation.signs 3 0x87b997619641))).map Grid.toRows)
private def box9611_11_gram16_run0 : Option (Grid 12) := box9611_11_gram16_run0Rows.map Grid.ofRows
private theorem box9611_11_gram16_run0_eq : (box9611_11_gram15_left.bind (run row9611Orientation.signs 3 0x87b997619641)) = box9611_11_gram16_run0 := by decide +kernel

private theorem box9611_11_gram16_run : box9611_11_gram15_left.bind (run row9611Orientation.signs 3 0x87b997619641) = box9611_11_gram16_run0 :=
  box9611_11_gram16_run0_eq

private def box9611_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram16_run0 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram16_left : Option (Grid 12) := box9611_11_gram16_leftRows.map Grid.ofRows
private theorem box9611_11_gram16_left_eq : splitChild? row9611Orientation.signs box9611_11_gram16_run0 0 0 1 8 (195853317081701) false = box9611_11_gram16_left := by decide +kernel

private def box9611_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram16_run0 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram16_right : Option (Grid 12) := box9611_11_gram16_rightRows.map Grid.ofRows
private theorem box9611_11_gram16_right_eq : splitChild? row9611Orientation.signs box9611_11_gram16_run0 0 0 1 8 (195853317081701) true = box9611_11_gram16_right := by decide +kernel

private def box9611_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram16_left.bind (run row9611Orientation.signs 32 0x943232619241923143212130321093b7b376926342632163b36276b1976193614361b26132616321213032107183216376b187913261632121303210b19898642163638196417631324061844381408187618031))).map Grid.toRows)
private def box9611_11_gram17_run0 : Option (Grid 12) := box9611_11_gram17_run0Rows.map Grid.ofRows
private theorem box9611_11_gram17_run0_eq : (box9611_11_gram16_left.bind (run row9611Orientation.signs 32 0x943232619241923143212130321093b7b376926342632163b36276b1976193614361b26132616321213032107183216376b187913261632121303210b19898642163638196417631324061844381408187618031)) = box9611_11_gram17_run0 := by decide +kernel

private def box9611_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram17_run0.bind (run row9611Orientation.signs 10 0x943232619241923143212130321093b7b3769263))).map Grid.toRows)
private def box9611_11_gram17_run32 : Option (Grid 12) := box9611_11_gram17_run32Rows.map Grid.ofRows
private theorem box9611_11_gram17_run32_eq : (box9611_11_gram17_run0.bind (run row9611Orientation.signs 10 0x943232619241923143212130321093b7b3769263)) = box9611_11_gram17_run32 := by decide +kernel

private theorem box9611_11_gram17_run : box9611_11_gram16_left.bind (run row9611Orientation.signs 42 0x943232619241923143212130321093b7b376926342632163b36276b1976193614361b26132616321213032107183216376b187913261632121303210b19898642163638196417631324061844381408187618031) = box9611_11_gram17_run32 :=
  run_from_eq row9611Orientation.signs 32 10 0x943232619241923143212130321093b7b376926342632163b36276b1976193614361b26132616321213032107183216376b187913261632121303210b19898642163638196417631324061844381408187618031 box9611_11_gram17_run0_eq (box9611_11_gram17_run32_eq)

def box9611_11_gram17 : Tree 12 := .close 42 0x943232619241923143212130321093b7b376926342632163b36276b1976193614361b26132616321213032107183216376b187913261632121303210b19898642163638196417631324061844381408187618031
private theorem box9611_11_gram17_checked : box9611_11_gram17.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram17_run (by decide +kernel)

private def box9611_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram16_right.bind (run row9611Orientation.signs 26 0x769474637691967176b974b9b498986471838791967197618761718376b1879187619864768163819641b1986184879143819841))).map Grid.toRows)
private def box9611_11_gram18_run0 : Option (Grid 12) := box9611_11_gram18_run0Rows.map Grid.ofRows
private theorem box9611_11_gram18_run0_eq : (box9611_11_gram16_right.bind (run row9611Orientation.signs 26 0x769474637691967176b974b9b498986471838791967197618761718376b1879187619864768163819641b1986184879143819841)) = box9611_11_gram18_run0 := by decide +kernel

private theorem box9611_11_gram18_run : box9611_11_gram16_right.bind (run row9611Orientation.signs 26 0x769474637691967176b974b9b498986471838791967197618761718376b1879187619864768163819641b1986184879143819841) = box9611_11_gram18_run0 :=
  box9611_11_gram18_run0_eq

def box9611_11_gram18 : Tree 12 := .close 26 0x769474637691967176b974b9b498986471838791967197618761718376b1879187619864768163819641b1986184879143819841
private theorem box9611_11_gram18_checked : box9611_11_gram18.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram18_run (by decide +kernel)

def box9611_11_gram16 : Tree 12 := .split 3 0x87b997619641 1 8 (195853317081701) box9611_11_gram17 box9611_11_gram18
private theorem box9611_11_gram16_checked : box9611_11_gram16.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram16_run box9611_11_gram16_left_eq box9611_11_gram16_right_eq box9611_11_gram17_checked box9611_11_gram18_checked

private def box9611_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram15_right.bind (run row9611Orientation.signs 1 0x9041))).map Grid.toRows)
private def box9611_11_gram19_run0 : Option (Grid 12) := box9611_11_gram19_run0Rows.map Grid.ofRows
private theorem box9611_11_gram19_run0_eq : (box9611_11_gram15_right.bind (run row9611Orientation.signs 1 0x9041)) = box9611_11_gram19_run0 := by decide +kernel

private theorem box9611_11_gram19_run : box9611_11_gram15_right.bind (run row9611Orientation.signs 1 0x9041) = box9611_11_gram19_run0 :=
  box9611_11_gram19_run0_eq

private def box9611_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram19_run0 0 0 1 8 (195853317081701) false).map Grid.toRows)
private def box9611_11_gram19_left : Option (Grid 12) := box9611_11_gram19_leftRows.map Grid.ofRows
private theorem box9611_11_gram19_left_eq : splitChild? row9611Orientation.signs box9611_11_gram19_run0 0 0 1 8 (195853317081701) false = box9611_11_gram19_left := by decide +kernel

private def box9611_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram19_run0 0 0 1 8 (195853317081701) true).map Grid.toRows)
private def box9611_11_gram19_right : Option (Grid 12) := box9611_11_gram19_rightRows.map Grid.ofRows
private theorem box9611_11_gram19_right_eq : splitChild? row9611Orientation.signs box9611_11_gram19_run0 0 0 1 8 (195853317081701) true = box9611_11_gram19_right := by decide +kernel

private def box9611_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram19_left.bind (run row9611Orientation.signs 32 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b39893b7b376b364926372634263216360329761936132616031632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031))).map Grid.toRows)
private def box9611_11_gram20_run0 : Option (Grid 12) := box9611_11_gram20_run0Rows.map Grid.ofRows
private theorem box9611_11_gram20_run0_eq : (box9611_11_gram19_left.bind (run row9611Orientation.signs 32 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b39893b7b376b364926372634263216360329761936132616031632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031)) = box9611_11_gram20_run0 := by decide +kernel

private def box9611_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram20_run0.bind (run row9611Orientation.signs 32 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b398))).map Grid.toRows)
private def box9611_11_gram20_run32 : Option (Grid 12) := box9611_11_gram20_run32Rows.map Grid.ofRows
private theorem box9611_11_gram20_run32_eq : (box9611_11_gram20_run0.bind (run row9611Orientation.signs 32 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b398)) = box9611_11_gram20_run32 := by decide +kernel

private theorem box9611_11_gram20_run : box9611_11_gram19_left.bind (run row9611Orientation.signs 64 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b39893b7b376b364926372634263216360329761936132616031632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031) = box9611_11_gram20_run32 :=
  run_from_eq row9611Orientation.signs 32 32 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b39893b7b376b364926372634263216360329761936132616031632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031 box9611_11_gram20_run0_eq (box9611_11_gram20_run32_eq)

def box9611_11_gram20 : Tree 12 := .close 64 0x9273926372637243743293617261326196419231632143212130321074b993b7b37642632163973261329361436192617261326192416321216021303210b39893b7b376b364926372634263216360329761936132616031632121303210b496216376b1638143619641324021303210b1986184216363814381408198418031
private theorem box9611_11_gram20_checked : box9611_11_gram20.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box9611_11_gram20_run (by decide +kernel)

private def box9611_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram19_right.bind (run row9611Orientation.signs 32 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b19761876195407430b39893b77183708370635062658087b974b9b39893b76084b364976193614031b496b376638476b1876143619641b1986184438198418031))).map Grid.toRows)
private def box9611_11_gram21_run0 : Option (Grid 12) := box9611_11_gram21_run0Rows.map Grid.ofRows
private theorem box9611_11_gram21_run0_eq : (box9611_11_gram19_right.bind (run row9611Orientation.signs 32 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b19761876195407430b39893b77183708370635062658087b974b9b39893b76084b364976193614031b496b376638476b1876143619641b1986184438198418031)) = box9611_11_gram21_run0 := by decide +kernel

private def box9611_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram21_run0.bind (run row9611Orientation.signs 32 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b1))).map Grid.toRows)
private def box9611_11_gram21_run32 : Option (Grid 12) := box9611_11_gram21_run32Rows.map Grid.ofRows
private theorem box9611_11_gram21_run32_eq : (box9611_11_gram21_run0.bind (run row9611Orientation.signs 32 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b1)) = box9611_11_gram21_run32 := by decide +kernel

private def box9611_11_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram21_run32.bind (run row9611Orientation.signs 32 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9))).map Grid.toRows)
private def box9611_11_gram21_run64 : Option (Grid 12) := box9611_11_gram21_run64Rows.map Grid.ofRows
private theorem box9611_11_gram21_run64_eq : (box9611_11_gram21_run32.bind (run row9611Orientation.signs 32 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9)) = box9611_11_gram21_run64 := by decide +kernel

private def box9611_11_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_gram21_run64.bind (run row9611Orientation.signs 3 0x769196717641))).map Grid.toRows)
private def box9611_11_gram21_run96 : Option (Grid 12) := box9611_11_gram21_run96Rows.map Grid.ofRows
private theorem box9611_11_gram21_run96_eq : (box9611_11_gram21_run64.bind (run row9611Orientation.signs 3 0x769196717641)) = box9611_11_gram21_run96 := by decide +kernel

private theorem box9611_11_gram21_run : box9611_11_gram19_right.bind (run row9611Orientation.signs 99 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b19761876195407430b39893b77183708370635062658087b974b9b39893b76084b364976193614031b496b376638476b1876143619641b1986184438198418031) = box9611_11_gram21_run96 :=
  run_from_eq row9611Orientation.signs 32 67 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b19761876195407430b39893b77183708370635062658087b974b9b39893b76084b364976193614031b496b376638476b1876143619641b1986184438198418031 box9611_11_gram21_run0_eq (run_from_eq row9611Orientation.signs 32 35 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b1 box9611_11_gram21_run32_eq (run_from_eq row9611Orientation.signs 32 3 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9 box9611_11_gram21_run64_eq (box9611_11_gram21_run96_eq)))

def box9611_11_gram21 : Tree 12 := .close 99 0x76919671764174b997a59540754074b975a995a77183708390439761876176419540754087b974b975a993b795a7b3767183708390439761876176419540754087b974b975a9b39893b795a7b37671837083904376b1976187617461754087b974b975a9b39893b795a7b3767183708376b197618761754087b974b9b39893b7b376718376b19761876195407430b39893b77183708370635062658087b974b9b39893b76084b364976193614031b496b376638476b1876143619641b1986184438198418031
private theorem box9611_11_gram21_checked : box9611_11_gram21.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box9611_11_gram21_run (by decide +kernel)

def box9611_11_gram19 : Tree 12 := .split 1 0x9041 1 8 (195853317081701) box9611_11_gram20 box9611_11_gram21
private theorem box9611_11_gram19_checked : box9611_11_gram19.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram19_run box9611_11_gram19_left_eq box9611_11_gram19_right_eq box9611_11_gram20_checked box9611_11_gram21_checked

def box9611_11_gram15 : Tree 12 := .split 5 0x32407631403161844381 1 9 (99733248854096) box9611_11_gram16 box9611_11_gram19
private theorem box9611_11_gram15_checked : box9611_11_gram15.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram15_run box9611_11_gram15_left_eq box9611_11_gram15_right_eq box9611_11_gram16_checked box9611_11_gram19_checked

def box9611_11_gram13 : Tree 12 := .split 3 0x2140b1944031 1 8 (182007776513963) box9611_11_gram14 box9611_11_gram15
private theorem box9611_11_gram13_checked : box9611_11_gram13.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram13_run box9611_11_gram13_left_eq box9611_11_gram13_right_eq box9611_11_gram14_checked box9611_11_gram15_checked

def box9611_11_gram3 : Tree 12 := .split 2 0x43616184 1 9 (77740127095028) box9611_11_gram4 box9611_11_gram13
private theorem box9611_11_gram3_checked : box9611_11_gram3.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box9611_11_gram3_run box9611_11_gram3_left_eq box9611_11_gram3_right_eq box9611_11_gram4_checked box9611_11_gram13_checked

def box9611_11_gram1 : Tree 12 := .split 10 0x8143431040314310403143104031431093414031 1 8 (154316695378488) box9611_11_gram2 box9611_11_gram3
theorem box9611_11_gram1_checked : box9611_11_gram1.checkToFrom row9611Orientation.signs (fun _ => false) box9611_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box9611_11_gram1_run box9611_11_gram1_left_eq box9611_11_gram1_right_eq box9611_11_gram2_checked box9611_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
