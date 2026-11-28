module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22604_9_start : Option (Grid 12) := box22604_9_startRows.map Grid.ofRows
private theorem box22604_9_start_eq : (some (angleStart row22604Pattern row22604Cuts (207112806300908, 207482242207841))) = box22604_9_start := by decide +kernel

private def box22604_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_start.bind (run row22604Orientation.signs 11 0x7154215332102153a8b2738254717351853132802130))).map Grid.toRows)
private def box22604_9_gram0_run0 : Option (Grid 12) := box22604_9_gram0_run0Rows.map Grid.ofRows
private theorem box22604_9_gram0_run0_eq : (box22604_9_start.bind (run row22604Orientation.signs 11 0x7154215332102153a8b2738254717351853132802130)) = box22604_9_gram0_run0 := by decide +kernel

private theorem box22604_9_gram0_run : box22604_9_start.bind (run row22604Orientation.signs 11 0x7154215332102153a8b2738254717351853132802130) = box22604_9_gram0_run0 :=
  box22604_9_gram0_run0_eq

private def box22604_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram0_run0 0 0 2 3 (48483017229654) false).map Grid.toRows)
private def box22604_9_gram0_left : Option (Grid 12) := box22604_9_gram0_leftRows.map Grid.ofRows
private theorem box22604_9_gram0_left_eq : splitChild? row22604Orientation.signs box22604_9_gram0_run0 0 0 2 3 (48483017229654) false = box22604_9_gram0_left := by decide +kernel

private def box22604_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram0_run0 0 0 2 3 (48483017229654) true).map Grid.toRows)
private def box22604_9_gram0_right : Option (Grid 12) := box22604_9_gram0_rightRows.map Grid.ofRows
private theorem box22604_9_gram0_right_eq : splitChild? row22604Orientation.signs box22604_9_gram0_run0 0 0 2 3 (48483017229654) true = box22604_9_gram0_right := by decide +kernel

private theorem box22604_9_gram1_run : box22604_9_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_9_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_9_gram0_left

private def box22604_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram0_left 0 0 0 9 (47005662409533) false).map Grid.toRows)
private def box22604_9_gram1_left : Option (Grid 12) := box22604_9_gram1_leftRows.map Grid.ofRows
private theorem box22604_9_gram1_left_eq : splitChild? row22604Orientation.signs box22604_9_gram0_left 0 0 0 9 (47005662409533) false = box22604_9_gram1_left := by decide +kernel

private def box22604_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram0_left 0 0 0 9 (47005662409533) true).map Grid.toRows)
private def box22604_9_gram1_right : Option (Grid 12) := box22604_9_gram1_rightRows.map Grid.ofRows
private theorem box22604_9_gram1_right_eq : splitChild? row22604Orientation.signs box22604_9_gram0_left 0 0 0 9 (47005662409533) true = box22604_9_gram1_right := by decide +kernel

private def box22604_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram1_left.bind (run row22604Orientation.signs 1 0x6490))).map Grid.toRows)
private def box22604_9_gram2_run0 : Option (Grid 12) := box22604_9_gram2_run0Rows.map Grid.ofRows
private theorem box22604_9_gram2_run0_eq : (box22604_9_gram1_left.bind (run row22604Orientation.signs 1 0x6490)) = box22604_9_gram2_run0 := by decide +kernel

private theorem box22604_9_gram2_run : box22604_9_gram1_left.bind (run row22604Orientation.signs 1 0x6490) = box22604_9_gram2_run0 :=
  box22604_9_gram2_run0_eq

private def box22604_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram2_run0 0 0 2 3 (35900212045784) false).map Grid.toRows)
private def box22604_9_gram2_left : Option (Grid 12) := box22604_9_gram2_leftRows.map Grid.ofRows
private theorem box22604_9_gram2_left_eq : splitChild? row22604Orientation.signs box22604_9_gram2_run0 0 0 2 3 (35900212045784) false = box22604_9_gram2_left := by decide +kernel

private def box22604_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram2_run0 0 0 2 3 (35900212045784) true).map Grid.toRows)
private def box22604_9_gram2_right : Option (Grid 12) := box22604_9_gram2_rightRows.map Grid.ofRows
private theorem box22604_9_gram2_right_eq : splitChild? row22604Orientation.signs box22604_9_gram2_run0 0 0 2 3 (35900212045784) true = box22604_9_gram2_right := by decide +kernel

private def box22604_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram2_left.bind (run row22604Orientation.signs 5 0x61526540215350212130))).map Grid.toRows)
private def box22604_9_gram3_run0 : Option (Grid 12) := box22604_9_gram3_run0Rows.map Grid.ofRows
private theorem box22604_9_gram3_run0_eq : (box22604_9_gram2_left.bind (run row22604Orientation.signs 5 0x61526540215350212130)) = box22604_9_gram3_run0 := by decide +kernel

private theorem box22604_9_gram3_run : box22604_9_gram2_left.bind (run row22604Orientation.signs 5 0x61526540215350212130) = box22604_9_gram3_run0 :=
  box22604_9_gram3_run0_eq

private def box22604_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram3_run0 0 0 0 9 (35161534635723) false).map Grid.toRows)
private def box22604_9_gram3_left : Option (Grid 12) := box22604_9_gram3_leftRows.map Grid.ofRows
private theorem box22604_9_gram3_left_eq : splitChild? row22604Orientation.signs box22604_9_gram3_run0 0 0 0 9 (35161534635723) false = box22604_9_gram3_left := by decide +kernel

private def box22604_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram3_run0 0 0 0 9 (35161534635723) true).map Grid.toRows)
private def box22604_9_gram3_right : Option (Grid 12) := box22604_9_gram3_rightRows.map Grid.ofRows
private theorem box22604_9_gram3_right_eq : splitChild? row22604Orientation.signs box22604_9_gram3_run0 0 0 0 9 (35161534635723) true = box22604_9_gram3_right := by decide +kernel

private def box22604_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram3_left.bind (run row22604Orientation.signs 13 0x6582853282969830803261909160619464906390439092309130))).map Grid.toRows)
private def box22604_9_gram4_run0 : Option (Grid 12) := box22604_9_gram4_run0Rows.map Grid.ofRows
private theorem box22604_9_gram4_run0_eq : (box22604_9_gram3_left.bind (run row22604Orientation.signs 13 0x6582853282969830803261909160619464906390439092309130)) = box22604_9_gram4_run0 := by decide +kernel

private theorem box22604_9_gram4_run : box22604_9_gram3_left.bind (run row22604Orientation.signs 13 0x6582853282969830803261909160619464906390439092309130) = box22604_9_gram4_run0 :=
  box22604_9_gram4_run0_eq

private def box22604_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram4_run0 0 0 2 3 (29608809453849) false).map Grid.toRows)
private def box22604_9_gram4_left : Option (Grid 12) := box22604_9_gram4_leftRows.map Grid.ofRows
private theorem box22604_9_gram4_left_eq : splitChild? row22604Orientation.signs box22604_9_gram4_run0 0 0 2 3 (29608809453849) false = box22604_9_gram4_left := by decide +kernel

private def box22604_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram4_run0 0 0 2 3 (29608809453849) true).map Grid.toRows)
private def box22604_9_gram4_right : Option (Grid 12) := box22604_9_gram4_rightRows.map Grid.ofRows
private theorem box22604_9_gram4_right_eq : splitChild? row22604Orientation.signs box22604_9_gram4_run0 0 0 2 3 (29608809453849) true = box22604_9_gram4_right := by decide +kernel

private def box22604_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram4_left.bind (run row22604Orientation.signs 25 0x8032403143624231649043908296928365824362423140319160983082969863436263526152803242318721502192302130))).map Grid.toRows)
private def box22604_9_gram5_run0 : Option (Grid 12) := box22604_9_gram5_run0Rows.map Grid.ofRows
private theorem box22604_9_gram5_run0_eq : (box22604_9_gram4_left.bind (run row22604Orientation.signs 25 0x8032403143624231649043908296928365824362423140319160983082969863436263526152803242318721502192302130)) = box22604_9_gram5_run0 := by decide +kernel

private theorem box22604_9_gram5_run : box22604_9_gram4_left.bind (run row22604Orientation.signs 25 0x8032403143624231649043908296928365824362423140319160983082969863436263526152803242318721502192302130) = box22604_9_gram5_run0 :=
  box22604_9_gram5_run0_eq

private def box22604_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram5_run0 0 0 0 9 (29239470748818) false).map Grid.toRows)
private def box22604_9_gram5_left : Option (Grid 12) := box22604_9_gram5_leftRows.map Grid.ofRows
private theorem box22604_9_gram5_left_eq : splitChild? row22604Orientation.signs box22604_9_gram5_run0 0 0 0 9 (29239470748818) false = box22604_9_gram5_left := by decide +kernel

private def box22604_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram5_run0 0 0 0 9 (29239470748818) true).map Grid.toRows)
private def box22604_9_gram5_right : Option (Grid 12) := box22604_9_gram5_rightRows.map Grid.ofRows
private theorem box22604_9_gram5_right_eq : splitChild? row22604Orientation.signs box22604_9_gram5_run0 0 0 0 9 (29239470748818) true = box22604_9_gram5_right := by decide +kernel

private def box22604_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram5_left.bind (run row22604Orientation.signs 9 0x85a6a893a36285329830a386a26565326390))).map Grid.toRows)
private def box22604_9_gram6_run0 : Option (Grid 12) := box22604_9_gram6_run0Rows.map Grid.ofRows
private theorem box22604_9_gram6_run0_eq : (box22604_9_gram5_left.bind (run row22604Orientation.signs 9 0x85a6a893a36285329830a386a26565326390)) = box22604_9_gram6_run0 := by decide +kernel

private theorem box22604_9_gram6_run : box22604_9_gram5_left.bind (run row22604Orientation.signs 9 0x85a6a893a36285329830a386a26565326390) = box22604_9_gram6_run0 :=
  box22604_9_gram6_run0_eq

def box22604_9_gram6 : Tree 12 := .close 9 0x85a6a893a36285329830a386a26565326390
private theorem box22604_9_gram6_checked : box22604_9_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_9_gram6_run (by decide +kernel)

private def box22604_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram5_right.bind (run row22604Orientation.signs 32 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273b382a0526490439098309586a2657364b2736582b382853280324031732143909510b28782969586719497647364986343914031649063904390983092309130))).map Grid.toRows)
private def box22604_9_gram7_run0 : Option (Grid 12) := box22604_9_gram7_run0Rows.map Grid.ofRows
private theorem box22604_9_gram7_run0_eq : (box22604_9_gram5_right.bind (run row22604Orientation.signs 32 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273b382a0526490439098309586a2657364b2736582b382853280324031732143909510b28782969586719497647364986343914031649063904390983092309130)) = box22604_9_gram7_run0 := by decide +kernel

private def box22604_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram7_run0.bind (run row22604Orientation.signs 18 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273))).map Grid.toRows)
private def box22604_9_gram7_run32 : Option (Grid 12) := box22604_9_gram7_run32Rows.map Grid.ofRows
private theorem box22604_9_gram7_run32_eq : (box22604_9_gram7_run0.bind (run row22604Orientation.signs 18 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273)) = box22604_9_gram7_run32 := by decide +kernel

private theorem box22604_9_gram7_run : box22604_9_gram5_right.bind (run row22604Orientation.signs 50 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273b382a0526490439098309586a2657364b2736582b382853280324031732143909510b28782969586719497647364986343914031649063904390983092309130) = box22604_9_gram7_run32 :=
  run_from_eq row22604Orientation.signs 32 18 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273b382a0526490439098309586a2657364b2736582b382853280324031732143909510b28782969586719497647364986343914031649063904390983092309130 box22604_9_gram7_run0_eq (box22604_9_gram7_run32_eq)

def box22604_9_gram7 : Tree 12 := .close 50 0x82a5a2b3b273a253b382a38285327321a890a36085a68296a386a095719497647364b273b382a0526490439098309586a2657364b2736582b382853280324031732143909510b28782969586719497647364986343914031649063904390983092309130
private theorem box22604_9_gram7_checked : box22604_9_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram7_run (by decide +kernel)

def box22604_9_gram5 : Tree 12 := .split 25 0x8032403143624231649043908296928365824362423140319160983082969863436263526152803242318721502192302130 0 9 (29239470748818) box22604_9_gram6 box22604_9_gram7
private theorem box22604_9_gram5_checked : box22604_9_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram5_run box22604_9_gram5_left_eq box22604_9_gram5_right_eq box22604_9_gram6_checked box22604_9_gram7_checked

private def box22604_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram4_right.bind (run row22604Orientation.signs 5 0x32512130532032512130))).map Grid.toRows)
private def box22604_9_gram8_run0 : Option (Grid 12) := box22604_9_gram8_run0Rows.map Grid.ofRows
private theorem box22604_9_gram8_run0_eq : (box22604_9_gram4_right.bind (run row22604Orientation.signs 5 0x32512130532032512130)) = box22604_9_gram8_run0 := by decide +kernel

private theorem box22604_9_gram8_run : box22604_9_gram4_right.bind (run row22604Orientation.signs 5 0x32512130532032512130) = box22604_9_gram8_run0 :=
  box22604_9_gram8_run0_eq

def box22604_9_gram8 : Tree 12 := .close 5 0x32512130532032512130
private theorem box22604_9_gram8_checked : box22604_9_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram8_run (by decide +kernel)

def box22604_9_gram4 : Tree 12 := .split 13 0x6582853282969830803261909160619464906390439092309130 2 3 (29608809453849) box22604_9_gram5 box22604_9_gram8
private theorem box22604_9_gram4_checked : box22604_9_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram4_run box22604_9_gram4_left_eq box22604_9_gram4_right_eq box22604_9_gram5_checked box22604_9_gram8_checked

private def box22604_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram3_right.bind (run row22604Orientation.signs 3 0x617497649140))).map Grid.toRows)
private def box22604_9_gram9_run0 : Option (Grid 12) := box22604_9_gram9_run0Rows.map Grid.ofRows
private theorem box22604_9_gram9_run0_eq : (box22604_9_gram3_right.bind (run row22604Orientation.signs 3 0x617497649140)) = box22604_9_gram9_run0 := by decide +kernel

private theorem box22604_9_gram9_run : box22604_9_gram3_right.bind (run row22604Orientation.signs 3 0x617497649140) = box22604_9_gram9_run0 :=
  box22604_9_gram9_run0_eq

private def box22604_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram9_run0 0 0 2 3 (29608809453849) false).map Grid.toRows)
private def box22604_9_gram9_left : Option (Grid 12) := box22604_9_gram9_leftRows.map Grid.ofRows
private theorem box22604_9_gram9_left_eq : splitChild? row22604Orientation.signs box22604_9_gram9_run0 0 0 2 3 (29608809453849) false = box22604_9_gram9_left := by decide +kernel

private def box22604_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram9_run0 0 0 2 3 (29608809453849) true).map Grid.toRows)
private def box22604_9_gram9_right : Option (Grid 12) := box22604_9_gram9_rightRows.map Grid.ofRows
private theorem box22604_9_gram9_right_eq : splitChild? row22604Orientation.signs box22604_9_gram9_run0 0 0 2 3 (29608809453849) true = box22604_9_gram9_right := by decide +kernel

private def box22604_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram9_left.bind (run row22604Orientation.signs 18 0x719497646490974140314390b17575327321719443919130916063526152803250212130))).map Grid.toRows)
private def box22604_9_gram10_run0 : Option (Grid 12) := box22604_9_gram10_run0Rows.map Grid.ofRows
private theorem box22604_9_gram10_run0_eq : (box22604_9_gram9_left.bind (run row22604Orientation.signs 18 0x719497646490974140314390b17575327321719443919130916063526152803250212130)) = box22604_9_gram10_run0 := by decide +kernel

private theorem box22604_9_gram10_run : box22604_9_gram9_left.bind (run row22604Orientation.signs 18 0x719497646490974140314390b17575327321719443919130916063526152803250212130) = box22604_9_gram10_run0 :=
  box22604_9_gram10_run0_eq

private def box22604_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram10_run0 0 0 0 9 (41083598522628) false).map Grid.toRows)
private def box22604_9_gram10_left : Option (Grid 12) := box22604_9_gram10_leftRows.map Grid.ofRows
private theorem box22604_9_gram10_left_eq : splitChild? row22604Orientation.signs box22604_9_gram10_run0 0 0 0 9 (41083598522628) false = box22604_9_gram10_left := by decide +kernel

private def box22604_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram10_run0 0 0 0 9 (41083598522628) true).map Grid.toRows)
private def box22604_9_gram10_right : Option (Grid 12) := box22604_9_gram10_rightRows.map Grid.ofRows
private theorem box22604_9_gram10_right_eq : splitChild? row22604Orientation.signs box22604_9_gram10_run0 0 0 0 9 (41083598522628) true = box22604_9_gram10_right := by decide +kernel

private def box22604_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram10_left.bind (run row22604Orientation.signs 32 0x71949764b382b182403164904390b287403187214390719497648296819340316490439098308032547197419541403143908296719498308032403143906540829661939863403163904390983092309130))).map Grid.toRows)
private def box22604_9_gram11_run0 : Option (Grid 12) := box22604_9_gram11_run0Rows.map Grid.ofRows
private theorem box22604_9_gram11_run0_eq : (box22604_9_gram10_left.bind (run row22604Orientation.signs 32 0x71949764b382b182403164904390b287403187214390719497648296819340316490439098308032547197419541403143908296719498308032403143906540829661939863403163904390983092309130)) = box22604_9_gram11_run0 := by decide +kernel

private def box22604_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram11_run0.bind (run row22604Orientation.signs 9 0x71949764b382b182403164904390b2874031))).map Grid.toRows)
private def box22604_9_gram11_run32 : Option (Grid 12) := box22604_9_gram11_run32Rows.map Grid.ofRows
private theorem box22604_9_gram11_run32_eq : (box22604_9_gram11_run0.bind (run row22604Orientation.signs 9 0x71949764b382b182403164904390b2874031)) = box22604_9_gram11_run32 := by decide +kernel

private theorem box22604_9_gram11_run : box22604_9_gram10_left.bind (run row22604Orientation.signs 41 0x71949764b382b182403164904390b287403187214390719497648296819340316490439098308032547197419541403143908296719498308032403143906540829661939863403163904390983092309130) = box22604_9_gram11_run32 :=
  run_from_eq row22604Orientation.signs 32 9 0x71949764b382b182403164904390b287403187214390719497648296819340316490439098308032547197419541403143908296719498308032403143906540829661939863403163904390983092309130 box22604_9_gram11_run0_eq (box22604_9_gram11_run32_eq)

private def box22604_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram11_run32 0 0 2 3 (26463108157881) false).map Grid.toRows)
private def box22604_9_gram11_left : Option (Grid 12) := box22604_9_gram11_leftRows.map Grid.ofRows
private theorem box22604_9_gram11_left_eq : splitChild? row22604Orientation.signs box22604_9_gram11_run32 0 0 2 3 (26463108157881) false = box22604_9_gram11_left := by decide +kernel

private def box22604_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram11_run32 0 0 2 3 (26463108157881) true).map Grid.toRows)
private def box22604_9_gram11_right : Option (Grid 12) := box22604_9_gram11_rightRows.map Grid.ofRows
private theorem box22604_9_gram11_right_eq : splitChild? row22604Orientation.signs box22604_9_gram11_run32 0 0 2 3 (26463108157881) true = box22604_9_gram11_right := by decide +kernel

private def box22604_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram11_left.bind (run row22604Orientation.signs 32 0xa185a875a175a7b3a19387b2b382a382a890a36085bab5a9a3b8a095a275b974b983b573b273a8b2b382a0528732b5328532b432a2968296a795a275b2739863b3829562635275329741954154314231732192302130))).map Grid.toRows)
private def box22604_9_gram12_run0 : Option (Grid 12) := box22604_9_gram12_run0Rows.map Grid.ofRows
private theorem box22604_9_gram12_run0_eq : (box22604_9_gram11_left.bind (run row22604Orientation.signs 32 0xa185a875a175a7b3a19387b2b382a382a890a36085bab5a9a3b8a095a275b974b983b573b273a8b2b382a0528732b5328532b432a2968296a795a275b2739863b3829562635275329741954154314231732192302130)) = box22604_9_gram12_run0 := by decide +kernel

private def box22604_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram12_run0.bind (run row22604Orientation.signs 11 0xa185a875a175a7b3a19387b2b382a382a890a36085ba))).map Grid.toRows)
private def box22604_9_gram12_run32 : Option (Grid 12) := box22604_9_gram12_run32Rows.map Grid.ofRows
private theorem box22604_9_gram12_run32_eq : (box22604_9_gram12_run0.bind (run row22604Orientation.signs 11 0xa185a875a175a7b3a19387b2b382a382a890a36085ba)) = box22604_9_gram12_run32 := by decide +kernel

private theorem box22604_9_gram12_run : box22604_9_gram11_left.bind (run row22604Orientation.signs 43 0xa185a875a175a7b3a19387b2b382a382a890a36085bab5a9a3b8a095a275b974b983b573b273a8b2b382a0528732b5328532b432a2968296a795a275b2739863b3829562635275329741954154314231732192302130) = box22604_9_gram12_run32 :=
  run_from_eq row22604Orientation.signs 32 11 0xa185a875a175a7b3a19387b2b382a382a890a36085bab5a9a3b8a095a275b974b983b573b273a8b2b382a0528732b5328532b432a2968296a795a275b2739863b3829562635275329741954154314231732192302130 box22604_9_gram12_run0_eq (box22604_9_gram12_run32_eq)

def box22604_9_gram12 : Tree 12 := .close 43 0xa185a875a175a7b3a19387b2b382a382a890a36085bab5a9a3b8a095a275b974b983b573b273a8b2b382a0528732b5328532b432a2968296a795a275b2739863b3829562635275329741954154314231732192302130
private theorem box22604_9_gram12_checked : box22604_9_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box22604_9_gram12_run (by decide +kernel)

private def box22604_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram11_right.bind (run row22604Orientation.signs 28 0x85bab5a9a876a795b974b983b5739863b382956263529832b53285327532b432b27197419531923142318721762173215321439092302130))).map Grid.toRows)
private def box22604_9_gram13_run0 : Option (Grid 12) := box22604_9_gram13_run0Rows.map Grid.ofRows
private theorem box22604_9_gram13_run0_eq : (box22604_9_gram11_right.bind (run row22604Orientation.signs 28 0x85bab5a9a876a795b974b983b5739863b382956263529832b53285327532b432b27197419531923142318721762173215321439092302130)) = box22604_9_gram13_run0 := by decide +kernel

private theorem box22604_9_gram13_run : box22604_9_gram11_right.bind (run row22604Orientation.signs 28 0x85bab5a9a876a795b974b983b5739863b382956263529832b53285327532b432b27197419531923142318721762173215321439092302130) = box22604_9_gram13_run0 :=
  box22604_9_gram13_run0_eq

def box22604_9_gram13 : Tree 12 := .close 28 0x85bab5a9a876a795b974b983b5739863b382956263529832b53285327532b432b27197419531923142318721762173215321439092302130
private theorem box22604_9_gram13_checked : box22604_9_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram13_run (by decide +kernel)

def box22604_9_gram11 : Tree 12 := .split 41 0x71949764b382b182403164904390b287403187214390719497648296819340316490439098308032547197419541403143908296719498308032403143906540829661939863403163904390983092309130 2 3 (26463108157881) box22604_9_gram12 box22604_9_gram13
private theorem box22604_9_gram11_checked : box22604_9_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram11_run box22604_9_gram11_left_eq box22604_9_gram11_right_eq box22604_9_gram12_checked box22604_9_gram13_checked

private def box22604_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram10_right.bind (run row22604Orientation.signs 32 0xa286a895a985a2859853a25382535382853285a6a386a8906540a095a05254719541543140314390a27540314390a79571945471974195415431403164904390a2967194976454719741403164904390983092309130))).map Grid.toRows)
private def box22604_9_gram14_run0 : Option (Grid 12) := box22604_9_gram14_run0Rows.map Grid.ofRows
private theorem box22604_9_gram14_run0_eq : (box22604_9_gram10_right.bind (run row22604Orientation.signs 32 0xa286a895a985a2859853a25382535382853285a6a386a8906540a095a05254719541543140314390a27540314390a79571945471974195415431403164904390a2967194976454719741403164904390983092309130)) = box22604_9_gram14_run0 := by decide +kernel

private def box22604_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram14_run0.bind (run row22604Orientation.signs 11 0xa286a895a985a2859853a25382535382853285a6a386))).map Grid.toRows)
private def box22604_9_gram14_run32 : Option (Grid 12) := box22604_9_gram14_run32Rows.map Grid.ofRows
private theorem box22604_9_gram14_run32_eq : (box22604_9_gram14_run0.bind (run row22604Orientation.signs 11 0xa286a895a985a2859853a25382535382853285a6a386)) = box22604_9_gram14_run32 := by decide +kernel

private theorem box22604_9_gram14_run : box22604_9_gram10_right.bind (run row22604Orientation.signs 43 0xa286a895a985a2859853a25382535382853285a6a386a8906540a095a05254719541543140314390a27540314390a79571945471974195415431403164904390a2967194976454719741403164904390983092309130) = box22604_9_gram14_run32 :=
  run_from_eq row22604Orientation.signs 32 11 0xa286a895a985a2859853a25382535382853285a6a386a8906540a095a05254719541543140314390a27540314390a79571945471974195415431403164904390a2967194976454719741403164904390983092309130 box22604_9_gram14_run0_eq (box22604_9_gram14_run32_eq)

def box22604_9_gram14 : Tree 12 := .close 43 0xa286a895a985a2859853a25382535382853285a6a386a8906540a095a05254719541543140314390a27540314390a79571945471974195415431403164904390a2967194976454719741403164904390983092309130
private theorem box22604_9_gram14_checked : box22604_9_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram14_run (by decide +kernel)

def box22604_9_gram10 : Tree 12 := .split 18 0x719497646490974140314390b17575327321719443919130916063526152803250212130 0 9 (41083598522628) box22604_9_gram11 box22604_9_gram14
private theorem box22604_9_gram10_checked : box22604_9_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram10_run box22604_9_gram10_left_eq box22604_9_gram10_right_eq box22604_9_gram11_checked box22604_9_gram14_checked

private def box22604_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram9_right.bind (run row22604Orientation.signs 5 0x32512130532032512130))).map Grid.toRows)
private def box22604_9_gram15_run0 : Option (Grid 12) := box22604_9_gram15_run0Rows.map Grid.ofRows
private theorem box22604_9_gram15_run0_eq : (box22604_9_gram9_right.bind (run row22604Orientation.signs 5 0x32512130532032512130)) = box22604_9_gram15_run0 := by decide +kernel

private theorem box22604_9_gram15_run : box22604_9_gram9_right.bind (run row22604Orientation.signs 5 0x32512130532032512130) = box22604_9_gram15_run0 :=
  box22604_9_gram15_run0_eq

def box22604_9_gram15 : Tree 12 := .close 5 0x32512130532032512130
private theorem box22604_9_gram15_checked : box22604_9_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram15_run (by decide +kernel)

def box22604_9_gram9 : Tree 12 := .split 3 0x617497649140 2 3 (29608809453849) box22604_9_gram10 box22604_9_gram15
private theorem box22604_9_gram9_checked : box22604_9_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_9_gram9_run box22604_9_gram9_left_eq box22604_9_gram9_right_eq box22604_9_gram10_checked box22604_9_gram15_checked

def box22604_9_gram3 : Tree 12 := .split 5 0x61526540215350212130 0 9 (35161534635723) box22604_9_gram4 box22604_9_gram9
private theorem box22604_9_gram3_checked : box22604_9_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram3_run box22604_9_gram3_left_eq box22604_9_gram3_right_eq box22604_9_gram4_checked box22604_9_gram9_checked

private def box22604_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_9_gram16_run0 : Option (Grid 12) := box22604_9_gram16_run0Rows.map Grid.ofRows
private theorem box22604_9_gram16_run0_eq : (box22604_9_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_9_gram16_run0 := by decide +kernel

private theorem box22604_9_gram16_run : box22604_9_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_9_gram16_run0 :=
  box22604_9_gram16_run0_eq

def box22604_9_gram16 : Tree 12 := .close 2 0x50212130
private theorem box22604_9_gram16_checked : box22604_9_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram16_run (by decide +kernel)

def box22604_9_gram2 : Tree 12 := .split 1 0x6490 2 3 (35900212045784) box22604_9_gram3 box22604_9_gram16
private theorem box22604_9_gram2_checked : box22604_9_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram2_run box22604_9_gram2_left_eq box22604_9_gram2_right_eq box22604_9_gram3_checked box22604_9_gram16_checked

private def box22604_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram1_right.bind (run row22604Orientation.signs 8 0x43515471719443919130976464909140))).map Grid.toRows)
private def box22604_9_gram17_run0 : Option (Grid 12) := box22604_9_gram17_run0Rows.map Grid.ofRows
private theorem box22604_9_gram17_run0_eq : (box22604_9_gram1_right.bind (run row22604Orientation.signs 8 0x43515471719443919130976464909140)) = box22604_9_gram17_run0 := by decide +kernel

private theorem box22604_9_gram17_run : box22604_9_gram1_right.bind (run row22604Orientation.signs 8 0x43515471719443919130976464909140) = box22604_9_gram17_run0 :=
  box22604_9_gram17_run0_eq

private def box22604_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram17_run0 0 0 2 3 (35900212045784) false).map Grid.toRows)
private def box22604_9_gram17_left : Option (Grid 12) := box22604_9_gram17_leftRows.map Grid.ofRows
private theorem box22604_9_gram17_left_eq : splitChild? row22604Orientation.signs box22604_9_gram17_run0 0 0 2 3 (35900212045784) false = box22604_9_gram17_left := by decide +kernel

private def box22604_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram17_run0 0 0 2 3 (35900212045784) true).map Grid.toRows)
private def box22604_9_gram17_right : Option (Grid 12) := box22604_9_gram17_rightRows.map Grid.ofRows
private theorem box22604_9_gram17_right_eq : splitChild? row22604Orientation.signs box22604_9_gram17_run0 0 0 2 3 (35900212045784) true = box22604_9_gram17_right := by decide +kernel

private def box22604_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram17_left.bind (run row22604Orientation.signs 3 0x403180322130))).map Grid.toRows)
private def box22604_9_gram18_run0 : Option (Grid 12) := box22604_9_gram18_run0Rows.map Grid.ofRows
private theorem box22604_9_gram18_run0_eq : (box22604_9_gram17_left.bind (run row22604Orientation.signs 3 0x403180322130)) = box22604_9_gram18_run0 := by decide +kernel

private theorem box22604_9_gram18_run : box22604_9_gram17_left.bind (run row22604Orientation.signs 3 0x403180322130) = box22604_9_gram18_run0 :=
  box22604_9_gram18_run0_eq

private def box22604_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram18_run0 0 0 0 9 (58849790183343) false).map Grid.toRows)
private def box22604_9_gram18_left : Option (Grid 12) := box22604_9_gram18_leftRows.map Grid.ofRows
private theorem box22604_9_gram18_left_eq : splitChild? row22604Orientation.signs box22604_9_gram18_run0 0 0 0 9 (58849790183343) false = box22604_9_gram18_left := by decide +kernel

private def box22604_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram18_run0 0 0 0 9 (58849790183343) true).map Grid.toRows)
private def box22604_9_gram18_right : Option (Grid 12) := box22604_9_gram18_rightRows.map Grid.ofRows
private theorem box22604_9_gram18_right_eq : splitChild? row22604Orientation.signs box22604_9_gram18_run0 0 0 0 9 (58849790183343) true = box22604_9_gram18_right := by decide +kernel

private def box22604_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram18_left.bind (run row22604Orientation.signs 8 0x54719541502171949764649063909130))).map Grid.toRows)
private def box22604_9_gram19_run0 : Option (Grid 12) := box22604_9_gram19_run0Rows.map Grid.ofRows
private theorem box22604_9_gram19_run0_eq : (box22604_9_gram18_left.bind (run row22604Orientation.signs 8 0x54719541502171949764649063909130)) = box22604_9_gram19_run0 := by decide +kernel

private theorem box22604_9_gram19_run : box22604_9_gram18_left.bind (run row22604Orientation.signs 8 0x54719541502171949764649063909130) = box22604_9_gram19_run0 :=
  box22604_9_gram19_run0_eq

private def box22604_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram19_run0 0 0 2 3 (29608809453849) false).map Grid.toRows)
private def box22604_9_gram19_left : Option (Grid 12) := box22604_9_gram19_leftRows.map Grid.ofRows
private theorem box22604_9_gram19_left_eq : splitChild? row22604Orientation.signs box22604_9_gram19_run0 0 0 2 3 (29608809453849) false = box22604_9_gram19_left := by decide +kernel

private def box22604_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_9_gram19_run0 0 0 2 3 (29608809453849) true).map Grid.toRows)
private def box22604_9_gram19_right : Option (Grid 12) := box22604_9_gram19_rightRows.map Grid.ofRows
private theorem box22604_9_gram19_right_eq : splitChild? row22604Orientation.signs box22604_9_gram19_run0 0 0 2 3 (29608809453849) true = box22604_9_gram19_right := by decide +kernel

private def box22604_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram19_left.bind (run row22604Orientation.signs 32 0xa953a3825382a8329531a395a28595a3a893a2538253538285a6a386a893a395a35253419531439095406540a386a8b2a362543140314390a296a27563529832853275327341534192314031732150214390654092302130))).map Grid.toRows)
private def box22604_9_gram20_run0 : Option (Grid 12) := box22604_9_gram20_run0Rows.map Grid.ofRows
private theorem box22604_9_gram20_run0_eq : (box22604_9_gram19_left.bind (run row22604Orientation.signs 32 0xa953a3825382a8329531a395a28595a3a893a2538253538285a6a386a893a395a35253419531439095406540a386a8b2a362543140314390a296a27563529832853275327341534192314031732150214390654092302130)) = box22604_9_gram20_run0 := by decide +kernel

private def box22604_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram20_run0.bind (run row22604Orientation.signs 12 0xa953a3825382a8329531a395a28595a3a893a25382535382))).map Grid.toRows)
private def box22604_9_gram20_run32 : Option (Grid 12) := box22604_9_gram20_run32Rows.map Grid.ofRows
private theorem box22604_9_gram20_run32_eq : (box22604_9_gram20_run0.bind (run row22604Orientation.signs 12 0xa953a3825382a8329531a395a28595a3a893a25382535382)) = box22604_9_gram20_run32 := by decide +kernel

private theorem box22604_9_gram20_run : box22604_9_gram19_left.bind (run row22604Orientation.signs 44 0xa953a3825382a8329531a395a28595a3a893a2538253538285a6a386a893a395a35253419531439095406540a386a8b2a362543140314390a296a27563529832853275327341534192314031732150214390654092302130) = box22604_9_gram20_run32 :=
  run_from_eq row22604Orientation.signs 32 12 0xa953a3825382a8329531a395a28595a3a893a2538253538285a6a386a893a395a35253419531439095406540a386a8b2a362543140314390a296a27563529832853275327341534192314031732150214390654092302130 box22604_9_gram20_run0_eq (box22604_9_gram20_run32_eq)

def box22604_9_gram20 : Tree 12 := .close 44 0xa953a3825382a8329531a395a28595a3a893a2538253538285a6a386a893a395a35253419531439095406540a386a8b2a362543140314390a296a27563529832853275327341534192314031732150214390654092302130
private theorem box22604_9_gram20_checked : box22604_9_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box22604_9_gram20_run (by decide +kernel)

private def box22604_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram19_right.bind (run row22604Orientation.signs 5 0x32512130532032512130))).map Grid.toRows)
private def box22604_9_gram21_run0 : Option (Grid 12) := box22604_9_gram21_run0Rows.map Grid.ofRows
private theorem box22604_9_gram21_run0_eq : (box22604_9_gram19_right.bind (run row22604Orientation.signs 5 0x32512130532032512130)) = box22604_9_gram21_run0 := by decide +kernel

private theorem box22604_9_gram21_run : box22604_9_gram19_right.bind (run row22604Orientation.signs 5 0x32512130532032512130) = box22604_9_gram21_run0 :=
  box22604_9_gram21_run0_eq

def box22604_9_gram21 : Tree 12 := .close 5 0x32512130532032512130
private theorem box22604_9_gram21_checked : box22604_9_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram21_run (by decide +kernel)

def box22604_9_gram19 : Tree 12 := .split 8 0x54719541502171949764649063909130 2 3 (29608809453849) box22604_9_gram20 box22604_9_gram21
private theorem box22604_9_gram19_checked : box22604_9_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram19_run box22604_9_gram19_left_eq box22604_9_gram19_right_eq box22604_9_gram20_checked box22604_9_gram21_checked

private def box22604_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram18_right.bind (run row22604Orientation.signs 32 0xa283a253a832a386a395a35295415431a8904390a360a0956352a0525471954154314031502143906540a296a27571949753215375329741954173415341543140316390439092309130))).map Grid.toRows)
private def box22604_9_gram22_run0 : Option (Grid 12) := box22604_9_gram22_run0Rows.map Grid.ofRows
private theorem box22604_9_gram22_run0_eq : (box22604_9_gram18_right.bind (run row22604Orientation.signs 32 0xa283a253a832a386a395a35295415431a8904390a360a0956352a0525471954154314031502143906540a296a27571949753215375329741954173415341543140316390439092309130)) = box22604_9_gram22_run0 := by decide +kernel

private def box22604_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram22_run0.bind (run row22604Orientation.signs 5 0xa283a253a832a386a395))).map Grid.toRows)
private def box22604_9_gram22_run32 : Option (Grid 12) := box22604_9_gram22_run32Rows.map Grid.ofRows
private theorem box22604_9_gram22_run32_eq : (box22604_9_gram22_run0.bind (run row22604Orientation.signs 5 0xa283a253a832a386a395)) = box22604_9_gram22_run32 := by decide +kernel

private theorem box22604_9_gram22_run : box22604_9_gram18_right.bind (run row22604Orientation.signs 37 0xa283a253a832a386a395a35295415431a8904390a360a0956352a0525471954154314031502143906540a296a27571949753215375329741954173415341543140316390439092309130) = box22604_9_gram22_run32 :=
  run_from_eq row22604Orientation.signs 32 5 0xa283a253a832a386a395a35295415431a8904390a360a0956352a0525471954154314031502143906540a296a27571949753215375329741954173415341543140316390439092309130 box22604_9_gram22_run0_eq (box22604_9_gram22_run32_eq)

def box22604_9_gram22 : Tree 12 := .close 37 0xa283a253a832a386a395a35295415431a8904390a360a0956352a0525471954154314031502143906540a296a27571949753215375329741954173415341543140316390439092309130
private theorem box22604_9_gram22_checked : box22604_9_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram22_run (by decide +kernel)

def box22604_9_gram18 : Tree 12 := .split 3 0x403180322130 0 9 (58849790183343) box22604_9_gram19 box22604_9_gram22
private theorem box22604_9_gram18_checked : box22604_9_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram18_run box22604_9_gram18_left_eq box22604_9_gram18_right_eq box22604_9_gram19_checked box22604_9_gram22_checked

private def box22604_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram17_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_9_gram23_run0 : Option (Grid 12) := box22604_9_gram23_run0Rows.map Grid.ofRows
private theorem box22604_9_gram23_run0_eq : (box22604_9_gram17_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_9_gram23_run0 := by decide +kernel

private theorem box22604_9_gram23_run : box22604_9_gram17_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_9_gram23_run0 :=
  box22604_9_gram23_run0_eq

def box22604_9_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_9_gram23_checked : box22604_9_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram23_run (by decide +kernel)

def box22604_9_gram17 : Tree 12 := .split 8 0x43515471719443919130976464909140 2 3 (35900212045784) box22604_9_gram18 box22604_9_gram23
private theorem box22604_9_gram17_checked : box22604_9_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_9_gram17_run box22604_9_gram17_left_eq box22604_9_gram17_right_eq box22604_9_gram18_checked box22604_9_gram23_checked

def box22604_9_gram1 : Tree 12 := .split 0 0x0 0 9 (47005662409533) box22604_9_gram2 box22604_9_gram17
private theorem box22604_9_gram1_checked : box22604_9_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_9_gram1_run box22604_9_gram1_left_eq box22604_9_gram1_right_eq box22604_9_gram2_checked box22604_9_gram17_checked

private def box22604_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_9_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_9_gram24_run0 : Option (Grid 12) := box22604_9_gram24_run0Rows.map Grid.ofRows
private theorem box22604_9_gram24_run0_eq : (box22604_9_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_9_gram24_run0 := by decide +kernel

private theorem box22604_9_gram24_run : box22604_9_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_9_gram24_run0 :=
  box22604_9_gram24_run0_eq

def box22604_9_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_9_gram24_checked : box22604_9_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_9_gram24_run (by decide +kernel)

def box22604_9_gram0 : Tree 12 := .split 11 0x7154215332102153a8b2738254717351853132802130 2 3 (48483017229654) box22604_9_gram1 box22604_9_gram24
private theorem box22604_9_gram0_checked : box22604_9_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_9_start = true :=
  Tree.checkToFrom_split_eq box22604_9_gram0_run box22604_9_gram0_left_eq box22604_9_gram0_right_eq box22604_9_gram1_checked box22604_9_gram24_checked

def box22604_9 : CoherenceTree 12 := .box box22604_9_gram0

theorem box22604_9_checked : box22604_9.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22604_9_gram0)
    box22604_9_start_eq box22604_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
