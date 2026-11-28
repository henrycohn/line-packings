module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22604_12_start : Option (Grid 12) := box22604_12_startRows.map Grid.ofRows
private theorem box22604_12_start_eq : (some (angleStart row22604Pattern row22604Cuts (208221114021707, 208590549928640))) = box22604_12_start := by decide +kernel

private def box22604_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_start.bind (run row22604Orientation.signs 10 0x2153547132107154215373827351853132802130))).map Grid.toRows)
private def box22604_12_gram0_run0 : Option (Grid 12) := box22604_12_gram0_run0Rows.map Grid.ofRows
private theorem box22604_12_gram0_run0_eq : (box22604_12_start.bind (run row22604Orientation.signs 10 0x2153547132107154215373827351853132802130)) = box22604_12_gram0_run0 := by decide +kernel

private theorem box22604_12_gram0_run : box22604_12_start.bind (run row22604Orientation.signs 10 0x2153547132107154215373827351853132802130) = box22604_12_gram0_run0 :=
  box22604_12_gram0_run0_eq

private def box22604_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram0_run0 0 0 2 3 (52105407301644) false).map Grid.toRows)
private def box22604_12_gram0_left : Option (Grid 12) := box22604_12_gram0_leftRows.map Grid.ofRows
private theorem box22604_12_gram0_left_eq : splitChild? row22604Orientation.signs box22604_12_gram0_run0 0 0 2 3 (52105407301644) false = box22604_12_gram0_left := by decide +kernel

private def box22604_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram0_run0 0 0 2 3 (52105407301644) true).map Grid.toRows)
private def box22604_12_gram0_right : Option (Grid 12) := box22604_12_gram0_rightRows.map Grid.ofRows
private theorem box22604_12_gram0_right_eq : splitChild? row22604Orientation.signs box22604_12_gram0_run0 0 0 2 3 (52105407301644) true = box22604_12_gram0_right := by decide +kernel

private theorem box22604_12_gram1_run : box22604_12_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_12_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_12_gram0_left

private def box22604_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram0_left 0 0 0 9 (50124754823910) false).map Grid.toRows)
private def box22604_12_gram1_left : Option (Grid 12) := box22604_12_gram1_leftRows.map Grid.ofRows
private theorem box22604_12_gram1_left_eq : splitChild? row22604Orientation.signs box22604_12_gram0_left 0 0 0 9 (50124754823910) false = box22604_12_gram1_left := by decide +kernel

private def box22604_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram0_left 0 0 0 9 (50124754823910) true).map Grid.toRows)
private def box22604_12_gram1_right : Option (Grid 12) := box22604_12_gram1_rightRows.map Grid.ofRows
private theorem box22604_12_gram1_right_eq : splitChild? row22604Orientation.signs box22604_12_gram0_left 0 0 0 9 (50124754823910) true = box22604_12_gram1_right := by decide +kernel

private theorem box22604_12_gram2_run : box22604_12_gram1_left.bind (run row22604Orientation.signs 0 0x0) = box22604_12_gram1_left :=
  run_from_zero row22604Orientation.signs 0 box22604_12_gram1_left

private def box22604_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram1_left 0 0 2 3 (39346784393051) false).map Grid.toRows)
private def box22604_12_gram2_left : Option (Grid 12) := box22604_12_gram2_leftRows.map Grid.ofRows
private theorem box22604_12_gram2_left_eq : splitChild? row22604Orientation.signs box22604_12_gram1_left 0 0 2 3 (39346784393051) false = box22604_12_gram2_left := by decide +kernel

private def box22604_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram1_left 0 0 2 3 (39346784393051) true).map Grid.toRows)
private def box22604_12_gram2_right : Option (Grid 12) := box22604_12_gram2_rightRows.map Grid.ofRows
private theorem box22604_12_gram2_right_eq : splitChild? row22604Orientation.signs box22604_12_gram1_left 0 0 2 3 (39346784393051) true = box22604_12_gram2_right := by decide +kernel

private def box22604_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram2_left.bind (run row22604Orientation.signs 1 0x8032))).map Grid.toRows)
private def box22604_12_gram3_run0 : Option (Grid 12) := box22604_12_gram3_run0Rows.map Grid.ofRows
private theorem box22604_12_gram3_run0_eq : (box22604_12_gram2_left.bind (run row22604Orientation.signs 1 0x8032)) = box22604_12_gram3_run0 := by decide +kernel

private theorem box22604_12_gram3_run : box22604_12_gram2_left.bind (run row22604Orientation.signs 1 0x8032) = box22604_12_gram3_run0 :=
  box22604_12_gram3_run0_eq

private def box22604_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram3_run0 0 0 0 9 (38356458154184) false).map Grid.toRows)
private def box22604_12_gram3_left : Option (Grid 12) := box22604_12_gram3_leftRows.map Grid.ofRows
private theorem box22604_12_gram3_left_eq : splitChild? row22604Orientation.signs box22604_12_gram3_run0 0 0 0 9 (38356458154184) false = box22604_12_gram3_left := by decide +kernel

private def box22604_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram3_run0 0 0 0 9 (38356458154184) true).map Grid.toRows)
private def box22604_12_gram3_right : Option (Grid 12) := box22604_12_gram3_rightRows.map Grid.ofRows
private theorem box22604_12_gram3_right_eq : splitChild? row22604Orientation.signs box22604_12_gram3_run0 0 0 0 9 (38356458154184) true = box22604_12_gram3_right := by decide +kernel

private def box22604_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram3_left.bind (run row22604Orientation.signs 7 0x6582853282966390983092309130))).map Grid.toRows)
private def box22604_12_gram4_run0 : Option (Grid 12) := box22604_12_gram4_run0Rows.map Grid.ofRows
private theorem box22604_12_gram4_run0_eq : (box22604_12_gram3_left.bind (run row22604Orientation.signs 7 0x6582853282966390983092309130)) = box22604_12_gram4_run0 := by decide +kernel

private theorem box22604_12_gram4_run : box22604_12_gram3_left.bind (run row22604Orientation.signs 7 0x6582853282966390983092309130) = box22604_12_gram4_run0 :=
  box22604_12_gram4_run0_eq

private def box22604_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram4_run0 0 0 2 3 (32967472938754) false).map Grid.toRows)
private def box22604_12_gram4_left : Option (Grid 12) := box22604_12_gram4_leftRows.map Grid.ofRows
private theorem box22604_12_gram4_left_eq : splitChild? row22604Orientation.signs box22604_12_gram4_run0 0 0 2 3 (32967472938754) false = box22604_12_gram4_left := by decide +kernel

private def box22604_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram4_run0 0 0 2 3 (32967472938754) true).map Grid.toRows)
private def box22604_12_gram4_right : Option (Grid 12) := box22604_12_gram4_rightRows.map Grid.ofRows
private theorem box22604_12_gram4_right_eq : splitChild? row22604Orientation.signs box22604_12_gram4_run0 0 0 2 3 (32967472938754) true = box22604_12_gram4_right := by decide +kernel

private def box22604_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram4_left.bind (run row22604Orientation.signs 13 0x619091606193658291808296b175986363526152502192302130))).map Grid.toRows)
private def box22604_12_gram5_run0 : Option (Grid 12) := box22604_12_gram5_run0Rows.map Grid.ofRows
private theorem box22604_12_gram5_run0_eq : (box22604_12_gram4_left.bind (run row22604Orientation.signs 13 0x619091606193658291808296b175986363526152502192302130)) = box22604_12_gram5_run0 := by decide +kernel

private theorem box22604_12_gram5_run : box22604_12_gram4_left.bind (run row22604Orientation.signs 13 0x619091606193658291808296b175986363526152502192302130) = box22604_12_gram5_run0 :=
  box22604_12_gram5_run0_eq

private def box22604_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram5_run0 0 0 0 9 (32472309819321) false).map Grid.toRows)
private def box22604_12_gram5_left : Option (Grid 12) := box22604_12_gram5_leftRows.map Grid.ofRows
private theorem box22604_12_gram5_left_eq : splitChild? row22604Orientation.signs box22604_12_gram5_run0 0 0 0 9 (32472309819321) false = box22604_12_gram5_left := by decide +kernel

private def box22604_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram5_run0 0 0 0 9 (32472309819321) true).map Grid.toRows)
private def box22604_12_gram5_right : Option (Grid 12) := box22604_12_gram5_rightRows.map Grid.ofRows
private theorem box22604_12_gram5_right_eq : splitChild? row22604Orientation.signs box22604_12_gram5_run0 0 0 0 9 (32472309819321) true = box22604_12_gram5_right := by decide +kernel

private def box22604_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram5_left.bind (run row22604Orientation.signs 15 0x85a6a895a862853295108296a26592839863956265326390983092309130))).map Grid.toRows)
private def box22604_12_gram6_run0 : Option (Grid 12) := box22604_12_gram6_run0Rows.map Grid.ofRows
private theorem box22604_12_gram6_run0_eq : (box22604_12_gram5_left.bind (run row22604Orientation.signs 15 0x85a6a895a862853295108296a26592839863956265326390983092309130)) = box22604_12_gram6_run0 := by decide +kernel

private theorem box22604_12_gram6_run : box22604_12_gram5_left.bind (run row22604Orientation.signs 15 0x85a6a895a862853295108296a26592839863956265326390983092309130) = box22604_12_gram6_run0 :=
  box22604_12_gram6_run0_eq

def box22604_12_gram6 : Tree 12 := .close 15 0x85a6a895a862853295108296a26592839863956265326390983092309130
private theorem box22604_12_gram6_checked : box22604_12_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_12_gram6_run (by decide +kernel)

private def box22604_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram5_right.bind (run row22604Orientation.signs 32 0x719497646582b382b182a051403164904390b2878296a1758193a8b28732753240318721732143909830719497648032439140919130951082969586986364906390916098309230))).map Grid.toRows)
private def box22604_12_gram7_run0 : Option (Grid 12) := box22604_12_gram7_run0Rows.map Grid.ofRows
private theorem box22604_12_gram7_run0_eq : (box22604_12_gram5_right.bind (run row22604Orientation.signs 32 0x719497646582b382b182a051403164904390b2878296a1758193a8b28732753240318721732143909830719497648032439140919130951082969586986364906390916098309230)) = box22604_12_gram7_run0 := by decide +kernel

private def box22604_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram7_run0.bind (run row22604Orientation.signs 4 0x719497646582b382))).map Grid.toRows)
private def box22604_12_gram7_run32 : Option (Grid 12) := box22604_12_gram7_run32Rows.map Grid.ofRows
private theorem box22604_12_gram7_run32_eq : (box22604_12_gram7_run0.bind (run row22604Orientation.signs 4 0x719497646582b382)) = box22604_12_gram7_run32 := by decide +kernel

private theorem box22604_12_gram7_run : box22604_12_gram5_right.bind (run row22604Orientation.signs 36 0x719497646582b382b182a051403164904390b2878296a1758193a8b28732753240318721732143909830719497648032439140919130951082969586986364906390916098309230) = box22604_12_gram7_run32 :=
  run_from_eq row22604Orientation.signs 32 4 0x719497646582b382b182a051403164904390b2878296a1758193a8b28732753240318721732143909830719497648032439140919130951082969586986364906390916098309230 box22604_12_gram7_run0_eq (box22604_12_gram7_run32_eq)

private def box22604_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram7_run32 0 0 2 3 (29777817211606) false).map Grid.toRows)
private def box22604_12_gram7_left : Option (Grid 12) := box22604_12_gram7_leftRows.map Grid.ofRows
private theorem box22604_12_gram7_left_eq : splitChild? row22604Orientation.signs box22604_12_gram7_run32 0 0 2 3 (29777817211606) false = box22604_12_gram7_left := by decide +kernel

private def box22604_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram7_run32 0 0 2 3 (29777817211606) true).map Grid.toRows)
private def box22604_12_gram7_right : Option (Grid 12) := box22604_12_gram7_rightRows.map Grid.ofRows
private theorem box22604_12_gram7_right_eq : splitChild? row22604Orientation.signs box22604_12_gram7_run32 0 0 2 3 (29777817211606) true = box22604_12_gram7_right := by decide +kernel

private def box22604_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram7_left.bind (run row22604Orientation.signs 8 0x85a665828532a8908296a09595629230))).map Grid.toRows)
private def box22604_12_gram8_run0 : Option (Grid 12) := box22604_12_gram8_run0Rows.map Grid.ofRows
private theorem box22604_12_gram8_run0_eq : (box22604_12_gram7_left.bind (run row22604Orientation.signs 8 0x85a665828532a8908296a09595629230)) = box22604_12_gram8_run0 := by decide +kernel

private theorem box22604_12_gram8_run : box22604_12_gram7_left.bind (run row22604Orientation.signs 8 0x85a665828532a8908296a09595629230) = box22604_12_gram8_run0 :=
  box22604_12_gram8_run0_eq

def box22604_12_gram8 : Tree 12 := .close 8 0x85a665828532a8908296a09595629230
private theorem box22604_12_gram8_checked : box22604_12_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box22604_12_gram8_run (by decide +kernel)

private def box22604_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram7_right.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5a895b9749764b983b5739863b482b3829562635297426342b53285327532b4328432b2719531923142316521732153216490439092302130))).map Grid.toRows)
private def box22604_12_gram9_run0 : Option (Grid 12) := box22604_12_gram9_run0Rows.map Grid.ofRows
private theorem box22604_12_gram9_run0_eq : (box22604_12_gram7_right.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5a895b9749764b983b5739863b482b3829562635297426342b53285327532b4328432b2719531923142316521732153216490439092302130)) = box22604_12_gram9_run0 := by decide +kernel

private def box22604_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram9_run0.bind (run row22604Orientation.signs 1 0x85ba))).map Grid.toRows)
private def box22604_12_gram9_run32 : Option (Grid 12) := box22604_12_gram9_run32Rows.map Grid.ofRows
private theorem box22604_12_gram9_run32_eq : (box22604_12_gram9_run0.bind (run row22604Orientation.signs 1 0x85ba)) = box22604_12_gram9_run32 := by decide +kernel

private theorem box22604_12_gram9_run : box22604_12_gram7_right.bind (run row22604Orientation.signs 33 0x85bab5a9a986958698a5a895b9749764b983b5739863b482b3829562635297426342b53285327532b4328432b2719531923142316521732153216490439092302130) = box22604_12_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 1 0x85bab5a9a986958698a5a895b9749764b983b5739863b482b3829562635297426342b53285327532b4328432b2719531923142316521732153216490439092302130 box22604_12_gram9_run0_eq (box22604_12_gram9_run32_eq)

def box22604_12_gram9 : Tree 12 := .close 33 0x85bab5a9a986958698a5a895b9749764b983b5739863b482b3829562635297426342b53285327532b4328432b2719531923142316521732153216490439092302130
private theorem box22604_12_gram9_checked : box22604_12_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram9_run (by decide +kernel)

def box22604_12_gram7 : Tree 12 := .split 36 0x719497646582b382b182a051403164904390b2878296a1758193a8b28732753240318721732143909830719497648032439140919130951082969586986364906390916098309230 2 3 (29777817211606) box22604_12_gram8 box22604_12_gram9
private theorem box22604_12_gram7_checked : box22604_12_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box22604_12_gram7_run box22604_12_gram7_left_eq box22604_12_gram7_right_eq box22604_12_gram8_checked box22604_12_gram9_checked

def box22604_12_gram5 : Tree 12 := .split 13 0x619091606193658291808296b175986363526152502192302130 0 9 (32472309819321) box22604_12_gram6 box22604_12_gram7
private theorem box22604_12_gram5_checked : box22604_12_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram5_run box22604_12_gram5_left_eq box22604_12_gram5_right_eq box22604_12_gram6_checked box22604_12_gram7_checked

private def box22604_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram4_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130))).map Grid.toRows)
private def box22604_12_gram10_run0 : Option (Grid 12) := box22604_12_gram10_run0Rows.map Grid.ofRows
private theorem box22604_12_gram10_run0_eq : (box22604_12_gram4_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130)) = box22604_12_gram10_run0 := by decide +kernel

private theorem box22604_12_gram10_run : box22604_12_gram4_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130) = box22604_12_gram10_run0 :=
  box22604_12_gram10_run0_eq

def box22604_12_gram10 : Tree 12 := .close 8 0x53212130532021535032325153212130
private theorem box22604_12_gram10_checked : box22604_12_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram10_run (by decide +kernel)

def box22604_12_gram4 : Tree 12 := .split 7 0x6582853282966390983092309130 2 3 (32967472938754) box22604_12_gram5 box22604_12_gram10
private theorem box22604_12_gram4_checked : box22604_12_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram4_run box22604_12_gram4_left_eq box22604_12_gram4_right_eq box22604_12_gram5_checked box22604_12_gram10_checked

private theorem box22604_12_gram11_run : box22604_12_gram3_right.bind (run row22604Orientation.signs 0 0x0) = box22604_12_gram3_right :=
  run_from_zero row22604Orientation.signs 0 box22604_12_gram3_right

private def box22604_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram3_right 0 0 2 3 (32967472938754) false).map Grid.toRows)
private def box22604_12_gram11_left : Option (Grid 12) := box22604_12_gram11_leftRows.map Grid.ofRows
private theorem box22604_12_gram11_left_eq : splitChild? row22604Orientation.signs box22604_12_gram3_right 0 0 2 3 (32967472938754) false = box22604_12_gram11_left := by decide +kernel

private def box22604_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram3_right 0 0 2 3 (32967472938754) true).map Grid.toRows)
private def box22604_12_gram11_right : Option (Grid 12) := box22604_12_gram11_rightRows.map Grid.ofRows
private theorem box22604_12_gram11_right_eq : splitChild? row22604Orientation.signs box22604_12_gram3_right 0 0 2 3 (32967472938754) true = box22604_12_gram11_right := by decide +kernel

private def box22604_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram11_left.bind (run row22604Orientation.signs 6 0x9180a2757532803250212130))).map Grid.toRows)
private def box22604_12_gram12_run0 : Option (Grid 12) := box22604_12_gram12_run0Rows.map Grid.ofRows
private theorem box22604_12_gram12_run0_eq : (box22604_12_gram11_left.bind (run row22604Orientation.signs 6 0x9180a2757532803250212130)) = box22604_12_gram12_run0 := by decide +kernel

private theorem box22604_12_gram12_run : box22604_12_gram11_left.bind (run row22604Orientation.signs 6 0x9180a2757532803250212130) = box22604_12_gram12_run0 :=
  box22604_12_gram12_run0_eq

private def box22604_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram12_run0 0 0 0 9 (44240606489047) false).map Grid.toRows)
private def box22604_12_gram12_left : Option (Grid 12) := box22604_12_gram12_leftRows.map Grid.ofRows
private theorem box22604_12_gram12_left_eq : splitChild? row22604Orientation.signs box22604_12_gram12_run0 0 0 0 9 (44240606489047) false = box22604_12_gram12_left := by decide +kernel

private def box22604_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram12_run0 0 0 0 9 (44240606489047) true).map Grid.toRows)
private def box22604_12_gram12_right : Option (Grid 12) := box22604_12_gram12_rightRows.map Grid.ofRows
private theorem box22604_12_gram12_right_eq : splitChild? row22604Orientation.signs box22604_12_gram12_run0 0 0 0 9 (44240606489047) true = box22604_12_gram12_right := by decide +kernel

private def box22604_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram12_left.bind (run row22604Orientation.signs 15 0xa0525471a275753240317321a29671949764439164906390439092309130))).map Grid.toRows)
private def box22604_12_gram13_run0 : Option (Grid 12) := box22604_12_gram13_run0Rows.map Grid.ofRows
private theorem box22604_12_gram13_run0_eq : (box22604_12_gram12_left.bind (run row22604Orientation.signs 15 0xa0525471a275753240317321a29671949764439164906390439092309130)) = box22604_12_gram13_run0 := by decide +kernel

private theorem box22604_12_gram13_run : box22604_12_gram12_left.bind (run row22604Orientation.signs 15 0xa0525471a275753240317321a29671949764439164906390439092309130) = box22604_12_gram13_run0 :=
  box22604_12_gram13_run0_eq

private def box22604_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram13_run0 0 0 2 3 (29777817211606) false).map Grid.toRows)
private def box22604_12_gram13_left : Option (Grid 12) := box22604_12_gram13_leftRows.map Grid.ofRows
private theorem box22604_12_gram13_left_eq : splitChild? row22604Orientation.signs box22604_12_gram13_run0 0 0 2 3 (29777817211606) false = box22604_12_gram13_left := by decide +kernel

private def box22604_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram13_run0 0 0 2 3 (29777817211606) true).map Grid.toRows)
private def box22604_12_gram13_right : Option (Grid 12) := box22604_12_gram13_rightRows.map Grid.ofRows
private theorem box22604_12_gram13_right_eq : splitChild? row22604Orientation.signs box22604_12_gram13_run0 0 0 2 3 (29777817211606) true = box22604_12_gram13_right := by decide +kernel

private def box22604_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram13_left.bind (run row22604Orientation.signs 32 0x32a6a385a285a8535382a3528532a851a251a19085a6a2968296a986a386a18698a5853281329541534154316521a89043908296a0956193986395626352954154314031502143906540983092302130))).map Grid.toRows)
private def box22604_12_gram14_run0 : Option (Grid 12) := box22604_12_gram14_run0Rows.map Grid.ofRows
private theorem box22604_12_gram14_run0_eq : (box22604_12_gram13_left.bind (run row22604Orientation.signs 32 0x32a6a385a285a8535382a3528532a851a251a19085a6a2968296a986a386a18698a5853281329541534154316521a89043908296a0956193986395626352954154314031502143906540983092302130)) = box22604_12_gram14_run0 := by decide +kernel

private def box22604_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram14_run0.bind (run row22604Orientation.signs 8 0x32a6a385a285a8535382a3528532a851))).map Grid.toRows)
private def box22604_12_gram14_run32 : Option (Grid 12) := box22604_12_gram14_run32Rows.map Grid.ofRows
private theorem box22604_12_gram14_run32_eq : (box22604_12_gram14_run0.bind (run row22604Orientation.signs 8 0x32a6a385a285a8535382a3528532a851)) = box22604_12_gram14_run32 := by decide +kernel

private theorem box22604_12_gram14_run : box22604_12_gram13_left.bind (run row22604Orientation.signs 40 0x32a6a385a285a8535382a3528532a851a251a19085a6a2968296a986a386a18698a5853281329541534154316521a89043908296a0956193986395626352954154314031502143906540983092302130) = box22604_12_gram14_run32 :=
  run_from_eq row22604Orientation.signs 32 8 0x32a6a385a285a8535382a3528532a851a251a19085a6a2968296a986a386a18698a5853281329541534154316521a89043908296a0956193986395626352954154314031502143906540983092302130 box22604_12_gram14_run0_eq (box22604_12_gram14_run32_eq)

def box22604_12_gram14 : Tree 12 := .close 40 0x32a6a385a285a8535382a3528532a851a251a19085a6a2968296a986a386a18698a5853281329541534154316521a89043908296a0956193986395626352954154314031502143906540983092302130
private theorem box22604_12_gram14_checked : box22604_12_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box22604_12_gram14_run (by decide +kernel)

private def box22604_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram13_right.bind (run row22604Orientation.signs 14 0x85a665828532a8908296a09598639562635298329231502165402130))).map Grid.toRows)
private def box22604_12_gram15_run0 : Option (Grid 12) := box22604_12_gram15_run0Rows.map Grid.ofRows
private theorem box22604_12_gram15_run0_eq : (box22604_12_gram13_right.bind (run row22604Orientation.signs 14 0x85a665828532a8908296a09598639562635298329231502165402130)) = box22604_12_gram15_run0 := by decide +kernel

private theorem box22604_12_gram15_run : box22604_12_gram13_right.bind (run row22604Orientation.signs 14 0x85a665828532a8908296a09598639562635298329231502165402130) = box22604_12_gram15_run0 :=
  box22604_12_gram15_run0_eq

def box22604_12_gram15 : Tree 12 := .close 14 0x85a665828532a8908296a09598639562635298329231502165402130
private theorem box22604_12_gram15_checked : box22604_12_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram15_run (by decide +kernel)

def box22604_12_gram13 : Tree 12 := .split 15 0xa0525471a275753240317321a29671949764439164906390439092309130 2 3 (29777817211606) box22604_12_gram14 box22604_12_gram15
private theorem box22604_12_gram13_checked : box22604_12_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram13_run box22604_12_gram13_left_eq box22604_12_gram13_right_eq box22604_12_gram14_checked box22604_12_gram15_checked

private def box22604_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram12_right.bind (run row22604Orientation.signs 32 0xa382a852a352a296a98698a595a3a8939853a25382535382853285a6a386a395a35295415431a8904390a3606540a09598636352a052547195415431403165409510a296719497644391649063904390983092309130))).map Grid.toRows)
private def box22604_12_gram16_run0 : Option (Grid 12) := box22604_12_gram16_run0Rows.map Grid.ofRows
private theorem box22604_12_gram16_run0_eq : (box22604_12_gram12_right.bind (run row22604Orientation.signs 32 0xa382a852a352a296a98698a595a3a8939853a25382535382853285a6a386a395a35295415431a8904390a3606540a09598636352a052547195415431403165409510a296719497644391649063904390983092309130)) = box22604_12_gram16_run0 := by decide +kernel

private def box22604_12_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram16_run0.bind (run row22604Orientation.signs 11 0xa382a852a352a296a98698a595a3a8939853a2538253))).map Grid.toRows)
private def box22604_12_gram16_run32 : Option (Grid 12) := box22604_12_gram16_run32Rows.map Grid.ofRows
private theorem box22604_12_gram16_run32_eq : (box22604_12_gram16_run0.bind (run row22604Orientation.signs 11 0xa382a852a352a296a98698a595a3a8939853a2538253)) = box22604_12_gram16_run32 := by decide +kernel

private theorem box22604_12_gram16_run : box22604_12_gram12_right.bind (run row22604Orientation.signs 43 0xa382a852a352a296a98698a595a3a8939853a25382535382853285a6a386a395a35295415431a8904390a3606540a09598636352a052547195415431403165409510a296719497644391649063904390983092309130) = box22604_12_gram16_run32 :=
  run_from_eq row22604Orientation.signs 32 11 0xa382a852a352a296a98698a595a3a8939853a25382535382853285a6a386a395a35295415431a8904390a3606540a09598636352a052547195415431403165409510a296719497644391649063904390983092309130 box22604_12_gram16_run0_eq (box22604_12_gram16_run32_eq)

def box22604_12_gram16 : Tree 12 := .close 43 0xa382a852a352a296a98698a595a3a8939853a25382535382853285a6a386a395a35295415431a8904390a3606540a09598636352a052547195415431403165409510a296719497644391649063904390983092309130
private theorem box22604_12_gram16_checked : box22604_12_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram16_run (by decide +kernel)

def box22604_12_gram12 : Tree 12 := .split 6 0x9180a2757532803250212130 0 9 (44240606489047) box22604_12_gram13 box22604_12_gram16
private theorem box22604_12_gram12_checked : box22604_12_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram12_run box22604_12_gram12_left_eq box22604_12_gram12_right_eq box22604_12_gram13_checked box22604_12_gram16_checked

private def box22604_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram11_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130))).map Grid.toRows)
private def box22604_12_gram17_run0 : Option (Grid 12) := box22604_12_gram17_run0Rows.map Grid.ofRows
private theorem box22604_12_gram17_run0_eq : (box22604_12_gram11_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130)) = box22604_12_gram17_run0 := by decide +kernel

private theorem box22604_12_gram17_run : box22604_12_gram11_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130) = box22604_12_gram17_run0 :=
  box22604_12_gram17_run0_eq

def box22604_12_gram17 : Tree 12 := .close 8 0x53212130532021535032325153212130
private theorem box22604_12_gram17_checked : box22604_12_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram17_run (by decide +kernel)

def box22604_12_gram11 : Tree 12 := .split 0 0x0 2 3 (32967472938754) box22604_12_gram12 box22604_12_gram17
private theorem box22604_12_gram11_checked : box22604_12_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_12_gram11_run box22604_12_gram11_left_eq box22604_12_gram11_right_eq box22604_12_gram12_checked box22604_12_gram17_checked

def box22604_12_gram3 : Tree 12 := .split 1 0x8032 0 9 (38356458154184) box22604_12_gram4 box22604_12_gram11
private theorem box22604_12_gram3_checked : box22604_12_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram3_run box22604_12_gram3_left_eq box22604_12_gram3_right_eq box22604_12_gram4_checked box22604_12_gram11_checked

private def box22604_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_12_gram18_run0 : Option (Grid 12) := box22604_12_gram18_run0Rows.map Grid.ofRows
private theorem box22604_12_gram18_run0_eq : (box22604_12_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_12_gram18_run0 := by decide +kernel

private theorem box22604_12_gram18_run : box22604_12_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_12_gram18_run0 :=
  box22604_12_gram18_run0_eq

def box22604_12_gram18 : Tree 12 := .close 2 0x50212130
private theorem box22604_12_gram18_checked : box22604_12_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram18_run (by decide +kernel)

def box22604_12_gram2 : Tree 12 := .split 0 0x0 2 3 (39346784393051) box22604_12_gram3 box22604_12_gram18
private theorem box22604_12_gram2_checked : box22604_12_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram2_run box22604_12_gram2_left_eq box22604_12_gram2_right_eq box22604_12_gram3_checked box22604_12_gram18_checked

private def box22604_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram1_right.bind (run row22604Orientation.signs 6 0x439195419130976464909140))).map Grid.toRows)
private def box22604_12_gram19_run0 : Option (Grid 12) := box22604_12_gram19_run0Rows.map Grid.ofRows
private theorem box22604_12_gram19_run0_eq : (box22604_12_gram1_right.bind (run row22604Orientation.signs 6 0x439195419130976464909140)) = box22604_12_gram19_run0 := by decide +kernel

private theorem box22604_12_gram19_run : box22604_12_gram1_right.bind (run row22604Orientation.signs 6 0x439195419130976464909140) = box22604_12_gram19_run0 :=
  box22604_12_gram19_run0_eq

private def box22604_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram19_run0 0 0 2 3 (39346784393051) false).map Grid.toRows)
private def box22604_12_gram19_left : Option (Grid 12) := box22604_12_gram19_leftRows.map Grid.ofRows
private theorem box22604_12_gram19_left_eq : splitChild? row22604Orientation.signs box22604_12_gram19_run0 0 0 2 3 (39346784393051) false = box22604_12_gram19_left := by decide +kernel

private def box22604_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram19_run0 0 0 2 3 (39346784393051) true).map Grid.toRows)
private def box22604_12_gram19_right : Option (Grid 12) := box22604_12_gram19_rightRows.map Grid.ofRows
private theorem box22604_12_gram19_right_eq : splitChild? row22604Orientation.signs box22604_12_gram19_run0 0 0 2 3 (39346784393051) true = box22604_12_gram19_right := by decide +kernel

private def box22604_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram19_left.bind (run row22604Orientation.signs 31 0xa275719497536352547195317194975340314390954065405341953154314031502143904031439043515341547140317194215385327532803243512130))).map Grid.toRows)
private def box22604_12_gram20_run0 : Option (Grid 12) := box22604_12_gram20_run0Rows.map Grid.ofRows
private theorem box22604_12_gram20_run0_eq : (box22604_12_gram19_left.bind (run row22604Orientation.signs 31 0xa275719497536352547195317194975340314390954065405341953154314031502143904031439043515341547140317194215385327532803243512130)) = box22604_12_gram20_run0 := by decide +kernel

private theorem box22604_12_gram20_run : box22604_12_gram19_left.bind (run row22604Orientation.signs 31 0xa275719497536352547195317194975340314390954065405341953154314031502143904031439043515341547140317194215385327532803243512130) = box22604_12_gram20_run0 :=
  box22604_12_gram20_run0_eq

private def box22604_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram20_run0 0 0 0 9 (61893051493636) false).map Grid.toRows)
private def box22604_12_gram20_left : Option (Grid 12) := box22604_12_gram20_leftRows.map Grid.ofRows
private theorem box22604_12_gram20_left_eq : splitChild? row22604Orientation.signs box22604_12_gram20_run0 0 0 0 9 (61893051493636) false = box22604_12_gram20_left := by decide +kernel

private def box22604_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram20_run0 0 0 0 9 (61893051493636) true).map Grid.toRows)
private def box22604_12_gram20_right : Option (Grid 12) := box22604_12_gram20_rightRows.map Grid.ofRows
private theorem box22604_12_gram20_right_eq : splitChild? row22604Orientation.signs box22604_12_gram20_run0 0 0 0 9 (61893051493636) true = box22604_12_gram20_right := by decide +kernel

private def box22604_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram20_left.bind (run row22604Orientation.signs 3 0x649063909130))).map Grid.toRows)
private def box22604_12_gram21_run0 : Option (Grid 12) := box22604_12_gram21_run0Rows.map Grid.ofRows
private theorem box22604_12_gram21_run0_eq : (box22604_12_gram20_left.bind (run row22604Orientation.signs 3 0x649063909130)) = box22604_12_gram21_run0 := by decide +kernel

private theorem box22604_12_gram21_run : box22604_12_gram20_left.bind (run row22604Orientation.signs 3 0x649063909130) = box22604_12_gram21_run0 :=
  box22604_12_gram21_run0_eq

private def box22604_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram21_run0 0 0 2 3 (32967472938754) false).map Grid.toRows)
private def box22604_12_gram21_left : Option (Grid 12) := box22604_12_gram21_leftRows.map Grid.ofRows
private theorem box22604_12_gram21_left_eq : splitChild? row22604Orientation.signs box22604_12_gram21_run0 0 0 2 3 (32967472938754) false = box22604_12_gram21_left := by decide +kernel

private def box22604_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_12_gram21_run0 0 0 2 3 (32967472938754) true).map Grid.toRows)
private def box22604_12_gram21_right : Option (Grid 12) := box22604_12_gram21_rightRows.map Grid.ofRows
private theorem box22604_12_gram21_right_eq : splitChild? row22604Orientation.signs box22604_12_gram21_run0 0 0 2 3 (32967472938754) true = box22604_12_gram21_right := by decide +kernel

private def box22604_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram21_left.bind (run row22604Orientation.signs 32 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341a89043906540a386a395a095a8b2a352a05254719531403143909540a296a27571949753a3626352853275327341534195314031502143909540654092302130))).map Grid.toRows)
private def box22604_12_gram22_run0 : Option (Grid 12) := box22604_12_gram22_run0Rows.map Grid.ofRows
private theorem box22604_12_gram22_run0_eq : (box22604_12_gram21_left.bind (run row22604Orientation.signs 32 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341a89043906540a386a395a095a8b2a352a05254719531403143909540a296a27571949753a3626352853275327341534195314031502143909540654092302130)) = box22604_12_gram22_run0 := by decide +kernel

private def box22604_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram22_run0.bind (run row22604Orientation.signs 18 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341))).map Grid.toRows)
private def box22604_12_gram22_run32 : Option (Grid 12) := box22604_12_gram22_run32Rows.map Grid.ofRows
private theorem box22604_12_gram22_run32_eq : (box22604_12_gram22_run0.bind (run row22604Orientation.signs 18 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341)) = box22604_12_gram22_run32 := by decide +kernel

private theorem box22604_12_gram22_run : box22604_12_gram21_left.bind (run row22604Orientation.signs 50 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341a89043906540a386a395a095a8b2a352a05254719531403143909540a296a27571949753a3626352853275327341534195314031502143909540654092302130) = box22604_12_gram22_run32 :=
  run_from_eq row22604Orientation.signs 32 18 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341a89043906540a386a395a095a8b2a352a05254719531403143909540a296a27571949753a3626352853275327341534195314031502143909540654092302130 box22604_12_gram22_run0_eq (box22604_12_gram22_run32_eq)

def box22604_12_gram22 : Tree 12 := .close 50 0xa263a25363a2a3825382a832a395a28595a3a25382535382a832953185a6a386a8325341a89043906540a386a395a095a8b2a352a05254719531403143909540a296a27571949753a3626352853275327341534195314031502143909540654092302130
private theorem box22604_12_gram22_checked : box22604_12_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box22604_12_gram22_run (by decide +kernel)

private def box22604_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram21_right.bind (run row22604Orientation.signs 6 0x532121302153325153212130))).map Grid.toRows)
private def box22604_12_gram23_run0 : Option (Grid 12) := box22604_12_gram23_run0Rows.map Grid.ofRows
private theorem box22604_12_gram23_run0_eq : (box22604_12_gram21_right.bind (run row22604Orientation.signs 6 0x532121302153325153212130)) = box22604_12_gram23_run0 := by decide +kernel

private theorem box22604_12_gram23_run : box22604_12_gram21_right.bind (run row22604Orientation.signs 6 0x532121302153325153212130) = box22604_12_gram23_run0 :=
  box22604_12_gram23_run0_eq

def box22604_12_gram23 : Tree 12 := .close 6 0x532121302153325153212130
private theorem box22604_12_gram23_checked : box22604_12_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram23_run (by decide +kernel)

def box22604_12_gram21 : Tree 12 := .split 3 0x649063909130 2 3 (32967472938754) box22604_12_gram22 box22604_12_gram23
private theorem box22604_12_gram21_checked : box22604_12_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram21_run box22604_12_gram21_left_eq box22604_12_gram21_right_eq box22604_12_gram22_checked box22604_12_gram23_checked

private def box22604_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram20_right.bind (run row22604Orientation.signs 32 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a05275325471435197419541734153415431403150214390a296a096719497532153a362753254714351974195417341534154314031649063904390986092309130))).map Grid.toRows)
private def box22604_12_gram24_run0 : Option (Grid 12) := box22604_12_gram24_run0Rows.map Grid.ofRows
private theorem box22604_12_gram24_run0_eq : (box22604_12_gram20_right.bind (run row22604Orientation.signs 32 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a05275325471435197419541734153415431403150214390a296a096719497532153a362753254714351974195417341534154314031649063904390986092309130)) = box22604_12_gram24_run0 := by decide +kernel

private def box22604_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram24_run0.bind (run row22604Orientation.signs 23 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a052))).map Grid.toRows)
private def box22604_12_gram24_run32 : Option (Grid 12) := box22604_12_gram24_run32Rows.map Grid.ofRows
private theorem box22604_12_gram24_run32_eq : (box22604_12_gram24_run0.bind (run row22604Orientation.signs 23 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a052)) = box22604_12_gram24_run32 := by decide +kernel

private theorem box22604_12_gram24_run : box22604_12_gram20_right.bind (run row22604Orientation.signs 55 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a05275325471435197419541734153415431403150214390a296a096719497532153a362753254714351974195417341534154314031649063904390986092309130) = box22604_12_gram24_run32 :=
  run_from_eq row22604Orientation.signs 32 23 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a05275325471435197419541734153415431403150214390a296a096719497532153a362753254714351974195417341534154314031649063904390986092309130 box22604_12_gram24_run0_eq (box22604_12_gram24_run32_eq)

def box22604_12_gram24 : Tree 12 := .close 55 0xa283a2538253a8325341439085a6a386a39563525471954154314031a89043906540a095a27571949753a352a05275325471435197419541734153415431403150214390a296a096719497532153a362753254714351974195417341534154314031649063904390986092309130
private theorem box22604_12_gram24_checked : box22604_12_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram20_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram24_run (by decide +kernel)

def box22604_12_gram20 : Tree 12 := .split 31 0xa275719497536352547195317194975340314390954065405341953154314031502143904031439043515341547140317194215385327532803243512130 0 9 (61893051493636) box22604_12_gram21 box22604_12_gram24
private theorem box22604_12_gram20_checked : box22604_12_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram20_run box22604_12_gram20_left_eq box22604_12_gram20_right_eq box22604_12_gram21_checked box22604_12_gram24_checked

private def box22604_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram19_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_12_gram25_run0 : Option (Grid 12) := box22604_12_gram25_run0Rows.map Grid.ofRows
private theorem box22604_12_gram25_run0_eq : (box22604_12_gram19_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_12_gram25_run0 := by decide +kernel

private theorem box22604_12_gram25_run : box22604_12_gram19_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_12_gram25_run0 :=
  box22604_12_gram25_run0_eq

def box22604_12_gram25 : Tree 12 := .close 2 0x50212130
private theorem box22604_12_gram25_checked : box22604_12_gram25.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram25_run (by decide +kernel)

def box22604_12_gram19 : Tree 12 := .split 6 0x439195419130976464909140 2 3 (39346784393051) box22604_12_gram20 box22604_12_gram25
private theorem box22604_12_gram19_checked : box22604_12_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_12_gram19_run box22604_12_gram19_left_eq box22604_12_gram19_right_eq box22604_12_gram20_checked box22604_12_gram25_checked

def box22604_12_gram1 : Tree 12 := .split 0 0x0 0 9 (50124754823910) box22604_12_gram2 box22604_12_gram19
private theorem box22604_12_gram1_checked : box22604_12_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_12_gram1_run box22604_12_gram1_left_eq box22604_12_gram1_right_eq box22604_12_gram2_checked box22604_12_gram19_checked

private def box22604_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_12_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_12_gram26_run0 : Option (Grid 12) := box22604_12_gram26_run0Rows.map Grid.ofRows
private theorem box22604_12_gram26_run0_eq : (box22604_12_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_12_gram26_run0 := by decide +kernel

private theorem box22604_12_gram26_run : box22604_12_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_12_gram26_run0 :=
  box22604_12_gram26_run0_eq

def box22604_12_gram26 : Tree 12 := .close 1 0x3120
private theorem box22604_12_gram26_checked : box22604_12_gram26.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_12_gram26_run (by decide +kernel)

def box22604_12_gram0 : Tree 12 := .split 10 0x2153547132107154215373827351853132802130 2 3 (52105407301644) box22604_12_gram1 box22604_12_gram26
private theorem box22604_12_gram0_checked : box22604_12_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_12_start = true :=
  Tree.checkToFrom_split_eq box22604_12_gram0_run box22604_12_gram0_left_eq box22604_12_gram0_right_eq box22604_12_gram1_checked box22604_12_gram26_checked

def box22604_12 : CoherenceTree 12 := .box box22604_12_gram0

theorem box22604_12_checked : box22604_12.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22604_12_gram0)
    box22604_12_start_eq box22604_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
