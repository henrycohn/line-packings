module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box22604_11_start : Option (Grid 12) := box22604_11_startRows.map Grid.ofRows
private theorem box22604_11_start_eq : (some (angleStart row22604Pattern row22604Cuts (207851678114774, 208221114021707))) = box22604_11_start := by decide +kernel

private def box22604_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_start.bind (run row22604Orientation.signs 12 0x21535471321071542153a8b2738254717351853132802130))).map Grid.toRows)
private def box22604_11_gram0_run0 : Option (Grid 12) := box22604_11_gram0_run0Rows.map Grid.ofRows
private theorem box22604_11_gram0_run0_eq : (box22604_11_start.bind (run row22604Orientation.signs 12 0x21535471321071542153a8b2738254717351853132802130)) = box22604_11_gram0_run0 := by decide +kernel

private theorem box22604_11_gram0_run : box22604_11_start.bind (run row22604Orientation.signs 12 0x21535471321071542153a8b2738254717351853132802130) = box22604_11_gram0_run0 :=
  box22604_11_gram0_run0_eq

private def box22604_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram0_run0 0 0 2 3 (50893214417732) false).map Grid.toRows)
private def box22604_11_gram0_left : Option (Grid 12) := box22604_11_gram0_leftRows.map Grid.ofRows
private theorem box22604_11_gram0_left_eq : splitChild? row22604Orientation.signs box22604_11_gram0_run0 0 0 2 3 (50893214417732) false = box22604_11_gram0_left := by decide +kernel

private def box22604_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram0_run0 0 0 2 3 (50893214417732) true).map Grid.toRows)
private def box22604_11_gram0_right : Option (Grid 12) := box22604_11_gram0_rightRows.map Grid.ofRows
private theorem box22604_11_gram0_right_eq : splitChild? row22604Orientation.signs box22604_11_gram0_run0 0 0 2 3 (50893214417732) true = box22604_11_gram0_right := by decide +kernel

private theorem box22604_11_gram1_run : box22604_11_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_11_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_11_gram0_left

private def box22604_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram0_left 0 0 0 9 (49083718974029) false).map Grid.toRows)
private def box22604_11_gram1_left : Option (Grid 12) := box22604_11_gram1_leftRows.map Grid.ofRows
private theorem box22604_11_gram1_left_eq : splitChild? row22604Orientation.signs box22604_11_gram0_left 0 0 0 9 (49083718974029) false = box22604_11_gram1_left := by decide +kernel

private def box22604_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram0_left 0 0 0 9 (49083718974029) true).map Grid.toRows)
private def box22604_11_gram1_right : Option (Grid 12) := box22604_11_gram1_rightRows.map Grid.ofRows
private theorem box22604_11_gram1_right_eq : splitChild? row22604Orientation.signs box22604_11_gram0_left 0 0 0 9 (49083718974029) true = box22604_11_gram1_right := by decide +kernel

private theorem box22604_11_gram2_run : box22604_11_gram1_left.bind (run row22604Orientation.signs 0 0x0) = box22604_11_gram1_left :=
  run_from_zero row22604Orientation.signs 0 box22604_11_gram1_left

private def box22604_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram1_left 0 0 2 3 (38194592411415) false).map Grid.toRows)
private def box22604_11_gram2_left : Option (Grid 12) := box22604_11_gram2_leftRows.map Grid.ofRows
private theorem box22604_11_gram2_left_eq : splitChild? row22604Orientation.signs box22604_11_gram1_left 0 0 2 3 (38194592411415) false = box22604_11_gram2_left := by decide +kernel

private def box22604_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram1_left 0 0 2 3 (38194592411415) true).map Grid.toRows)
private def box22604_11_gram2_right : Option (Grid 12) := box22604_11_gram2_rightRows.map Grid.ofRows
private theorem box22604_11_gram2_right_eq : splitChild? row22604Orientation.signs box22604_11_gram1_left 0 0 2 3 (38194592411415) true = box22604_11_gram2_right := by decide +kernel

private def box22604_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram2_left.bind (run row22604Orientation.signs 1 0x8032))).map Grid.toRows)
private def box22604_11_gram3_run0 : Option (Grid 12) := box22604_11_gram3_run0Rows.map Grid.ofRows
private theorem box22604_11_gram3_run0_eq : (box22604_11_gram2_left.bind (run row22604Orientation.signs 1 0x8032)) = box22604_11_gram3_run0 := by decide +kernel

private theorem box22604_11_gram3_run : box22604_11_gram2_left.bind (run row22604Orientation.signs 1 0x8032) = box22604_11_gram3_run0 :=
  box22604_11_gram3_run0_eq

private def box22604_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram3_run0 0 0 0 9 (37289844689563) false).map Grid.toRows)
private def box22604_11_gram3_left : Option (Grid 12) := box22604_11_gram3_leftRows.map Grid.ofRows
private theorem box22604_11_gram3_left_eq : splitChild? row22604Orientation.signs box22604_11_gram3_run0 0 0 0 9 (37289844689563) false = box22604_11_gram3_left := by decide +kernel

private def box22604_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram3_run0 0 0 0 9 (37289844689563) true).map Grid.toRows)
private def box22604_11_gram3_right : Option (Grid 12) := box22604_11_gram3_rightRows.map Grid.ofRows
private theorem box22604_11_gram3_right_eq : splitChild? row22604Orientation.signs box22604_11_gram3_run0 0 0 0 9 (37289844689563) true = box22604_11_gram3_right := by decide +kernel

private def box22604_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram3_left.bind (run row22604Orientation.signs 6 0x658285328296639098309230))).map Grid.toRows)
private def box22604_11_gram4_run0 : Option (Grid 12) := box22604_11_gram4_run0Rows.map Grid.ofRows
private theorem box22604_11_gram4_run0_eq : (box22604_11_gram3_left.bind (run row22604Orientation.signs 6 0x658285328296639098309230)) = box22604_11_gram4_run0 := by decide +kernel

private theorem box22604_11_gram4_run : box22604_11_gram3_left.bind (run row22604Orientation.signs 6 0x658285328296639098309230) = box22604_11_gram4_run0 :=
  box22604_11_gram4_run0_eq

private def box22604_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram4_run0 0 0 2 3 (31845281408256) false).map Grid.toRows)
private def box22604_11_gram4_left : Option (Grid 12) := box22604_11_gram4_leftRows.map Grid.ofRows
private theorem box22604_11_gram4_left_eq : splitChild? row22604Orientation.signs box22604_11_gram4_run0 0 0 2 3 (31845281408256) false = box22604_11_gram4_left := by decide +kernel

private def box22604_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram4_run0 0 0 2 3 (31845281408256) true).map Grid.toRows)
private def box22604_11_gram4_right : Option (Grid 12) := box22604_11_gram4_rightRows.map Grid.ofRows
private theorem box22604_11_gram4_right_eq : splitChild? row22604Orientation.signs box22604_11_gram4_run0 0 0 2 3 (31845281408256) true = box22604_11_gram4_right := by decide +kernel

private def box22604_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram4_left.bind (run row22604Orientation.signs 8 0x65828032829698636352502192302130))).map Grid.toRows)
private def box22604_11_gram5_run0 : Option (Grid 12) := box22604_11_gram5_run0Rows.map Grid.ofRows
private theorem box22604_11_gram5_run0_eq : (box22604_11_gram4_left.bind (run row22604Orientation.signs 8 0x65828032829698636352502192302130)) = box22604_11_gram5_run0 := by decide +kernel

private theorem box22604_11_gram5_run : box22604_11_gram4_left.bind (run row22604Orientation.signs 8 0x65828032829698636352502192302130) = box22604_11_gram5_run0 :=
  box22604_11_gram5_run0_eq

private def box22604_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram5_run0 0 0 0 9 (31392907547330) false).map Grid.toRows)
private def box22604_11_gram5_left : Option (Grid 12) := box22604_11_gram5_leftRows.map Grid.ofRows
private theorem box22604_11_gram5_left_eq : splitChild? row22604Orientation.signs box22604_11_gram5_run0 0 0 0 9 (31392907547330) false = box22604_11_gram5_left := by decide +kernel

private def box22604_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram5_run0 0 0 0 9 (31392907547330) true).map Grid.toRows)
private def box22604_11_gram5_right : Option (Grid 12) := box22604_11_gram5_rightRows.map Grid.ofRows
private theorem box22604_11_gram5_right_eq : splitChild? row22604Orientation.signs box22604_11_gram5_run0 0 0 0 9 (31392907547330) true = box22604_11_gram5_right := by decide +kernel

private def box22604_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram5_left.bind (run row22604Orientation.signs 13 0x85a6a8958532951085a682969586986365326390983091309510))).map Grid.toRows)
private def box22604_11_gram6_run0 : Option (Grid 12) := box22604_11_gram6_run0Rows.map Grid.ofRows
private theorem box22604_11_gram6_run0_eq : (box22604_11_gram5_left.bind (run row22604Orientation.signs 13 0x85a6a8958532951085a682969586986365326390983091309510)) = box22604_11_gram6_run0 := by decide +kernel

private theorem box22604_11_gram6_run : box22604_11_gram5_left.bind (run row22604Orientation.signs 13 0x85a6a8958532951085a682969586986365326390983091309510) = box22604_11_gram6_run0 :=
  box22604_11_gram6_run0_eq

def box22604_11_gram6 : Tree 12 := .close 13 0x85a6a8958532951085a682969586986365326390983091309510
private theorem box22604_11_gram6_checked : box22604_11_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_11_gram6_run (by decide +kernel)

private def box22604_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram5_right.bind (run row22604Orientation.signs 20 0x835285a6829698a5a890a095a0529586a286a2656582853295108296958698636390983092309130))).map Grid.toRows)
private def box22604_11_gram7_run0 : Option (Grid 12) := box22604_11_gram7_run0Rows.map Grid.ofRows
private theorem box22604_11_gram7_run0_eq : (box22604_11_gram5_right.bind (run row22604Orientation.signs 20 0x835285a6829698a5a890a095a0529586a286a2656582853295108296958698636390983092309130)) = box22604_11_gram7_run0 := by decide +kernel

private theorem box22604_11_gram7_run : box22604_11_gram5_right.bind (run row22604Orientation.signs 20 0x835285a6829698a5a890a095a0529586a286a2656582853295108296958698636390983092309130) = box22604_11_gram7_run0 :=
  box22604_11_gram7_run0_eq

def box22604_11_gram7 : Tree 12 := .close 20 0x835285a6829698a5a890a095a0529586a286a2656582853295108296958698636390983092309130
private theorem box22604_11_gram7_checked : box22604_11_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram7_run (by decide +kernel)

def box22604_11_gram5 : Tree 12 := .split 8 0x65828032829698636352502192302130 0 9 (31392907547330) box22604_11_gram6 box22604_11_gram7
private theorem box22604_11_gram5_checked : box22604_11_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram5_run box22604_11_gram5_left_eq box22604_11_gram5_right_eq box22604_11_gram6_checked box22604_11_gram7_checked

private def box22604_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram4_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130))).map Grid.toRows)
private def box22604_11_gram8_run0 : Option (Grid 12) := box22604_11_gram8_run0Rows.map Grid.ofRows
private theorem box22604_11_gram8_run0_eq : (box22604_11_gram4_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130)) = box22604_11_gram8_run0 := by decide +kernel

private theorem box22604_11_gram8_run : box22604_11_gram4_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130) = box22604_11_gram8_run0 :=
  box22604_11_gram8_run0_eq

def box22604_11_gram8 : Tree 12 := .close 8 0x53212130532021535032325153212130
private theorem box22604_11_gram8_checked : box22604_11_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram8_run (by decide +kernel)

def box22604_11_gram4 : Tree 12 := .split 6 0x658285328296639098309230 2 3 (31845281408256) box22604_11_gram5 box22604_11_gram8
private theorem box22604_11_gram4_checked : box22604_11_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram4_run box22604_11_gram4_left_eq box22604_11_gram4_right_eq box22604_11_gram5_checked box22604_11_gram8_checked

private def box22604_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram3_right.bind (run row22604Orientation.signs 3 0x976464906390))).map Grid.toRows)
private def box22604_11_gram9_run0 : Option (Grid 12) := box22604_11_gram9_run0Rows.map Grid.ofRows
private theorem box22604_11_gram9_run0_eq : (box22604_11_gram3_right.bind (run row22604Orientation.signs 3 0x976464906390)) = box22604_11_gram9_run0 := by decide +kernel

private theorem box22604_11_gram9_run : box22604_11_gram3_right.bind (run row22604Orientation.signs 3 0x976464906390) = box22604_11_gram9_run0 :=
  box22604_11_gram9_run0_eq

private def box22604_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram9_run0 0 0 2 3 (31845281408256) false).map Grid.toRows)
private def box22604_11_gram9_left : Option (Grid 12) := box22604_11_gram9_leftRows.map Grid.ofRows
private theorem box22604_11_gram9_left_eq : splitChild? row22604Orientation.signs box22604_11_gram9_run0 0 0 2 3 (31845281408256) false = box22604_11_gram9_left := by decide +kernel

private def box22604_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram9_run0 0 0 2 3 (31845281408256) true).map Grid.toRows)
private def box22604_11_gram9_right : Option (Grid 12) := box22604_11_gram9_rightRows.map Grid.ofRows
private theorem box22604_11_gram9_right_eq : splitChild? row22604Orientation.signs box22604_11_gram9_run0 0 0 2 3 (31845281408256) true = box22604_11_gram9_right := by decide +kernel

private def box22604_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram9_left.bind (run row22604Orientation.signs 14 0xa362a275753273217194913091809863635265408532803250212130))).map Grid.toRows)
private def box22604_11_gram10_run0 : Option (Grid 12) := box22604_11_gram10_run0Rows.map Grid.ofRows
private theorem box22604_11_gram10_run0_eq : (box22604_11_gram9_left.bind (run row22604Orientation.signs 14 0xa362a275753273217194913091809863635265408532803250212130)) = box22604_11_gram10_run0 := by decide +kernel

private theorem box22604_11_gram10_run : box22604_11_gram9_left.bind (run row22604Orientation.signs 14 0xa362a275753273217194913091809863635265408532803250212130) = box22604_11_gram10_run0 :=
  box22604_11_gram10_run0_eq

private def box22604_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram10_run0 0 0 0 9 (43186781831796) false).map Grid.toRows)
private def box22604_11_gram10_left : Option (Grid 12) := box22604_11_gram10_leftRows.map Grid.ofRows
private theorem box22604_11_gram10_left_eq : splitChild? row22604Orientation.signs box22604_11_gram10_run0 0 0 0 9 (43186781831796) false = box22604_11_gram10_left := by decide +kernel

private def box22604_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram10_run0 0 0 0 9 (43186781831796) true).map Grid.toRows)
private def box22604_11_gram10_right : Option (Grid 12) := box22604_11_gram10_rightRows.map Grid.ofRows
private theorem box22604_11_gram10_right_eq : splitChild? row22604Orientation.signs box22604_11_gram10_run0 0 0 0 9 (43186781831796) true = box22604_11_gram10_right := by decide +kernel

private def box22604_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram10_left.bind (run row22604Orientation.signs 20 0x80325471954140314390829671949764649098308032403182964391974163904390983092309130))).map Grid.toRows)
private def box22604_11_gram11_run0 : Option (Grid 12) := box22604_11_gram11_run0Rows.map Grid.ofRows
private theorem box22604_11_gram11_run0_eq : (box22604_11_gram10_left.bind (run row22604Orientation.signs 20 0x80325471954140314390829671949764649098308032403182964391974163904390983092309130)) = box22604_11_gram11_run0 := by decide +kernel

private theorem box22604_11_gram11_run : box22604_11_gram10_left.bind (run row22604Orientation.signs 20 0x80325471954140314390829671949764649098308032403182964391974163904390983092309130) = box22604_11_gram11_run0 :=
  box22604_11_gram11_run0_eq

private def box22604_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram11_run0 0 0 2 3 (28670625906677) false).map Grid.toRows)
private def box22604_11_gram11_left : Option (Grid 12) := box22604_11_gram11_leftRows.map Grid.ofRows
private theorem box22604_11_gram11_left_eq : splitChild? row22604Orientation.signs box22604_11_gram11_run0 0 0 2 3 (28670625906677) false = box22604_11_gram11_left := by decide +kernel

private def box22604_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram11_run0 0 0 2 3 (28670625906677) true).map Grid.toRows)
private def box22604_11_gram11_right : Option (Grid 12) := box22604_11_gram11_rightRows.map Grid.ofRows
private theorem box22604_11_gram11_right_eq : splitChild? row22604Orientation.signs box22604_11_gram11_run0 0 0 2 3 (28670625906677) true = box22604_11_gram11_right := by decide +kernel

private def box22604_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram11_left.bind (run row22604Orientation.signs 32 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273b382a3527621652173219830b287a2968296a386a27571949764619398639562a362635287327532803297419541543187217321649043906540983092302130))).map Grid.toRows)
private def box22604_11_gram12_run0 : Option (Grid 12) := box22604_11_gram12_run0Rows.map Grid.ofRows
private theorem box22604_11_gram12_run0_eq : (box22604_11_gram11_left.bind (run row22604Orientation.signs 32 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273b382a3527621652173219830b287a2968296a386a27571949764619398639562a362635287327532803297419541543187217321649043906540983092302130)) = box22604_11_gram12_run0 := by decide +kernel

private def box22604_11_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram12_run0.bind (run row22604Orientation.signs 15 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273))).map Grid.toRows)
private def box22604_11_gram12_run32 : Option (Grid 12) := box22604_11_gram12_run32Rows.map Grid.ofRows
private theorem box22604_11_gram12_run32_eq : (box22604_11_gram12_run0.bind (run row22604Orientation.signs 15 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273)) = box22604_11_gram12_run32 := by decide +kernel

private theorem box22604_11_gram12_run : box22604_11_gram11_left.bind (run row22604Orientation.signs 47 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273b382a3527621652173219830b287a2968296a386a27571949764619398639562a362635287327532803297419541543187217321649043906540983092302130) = box22604_11_gram12_run32 :=
  run_from_eq row22604Orientation.signs 32 15 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273b382a3527621652173219830b287a2968296a386a27571949764619398639562a362635287327532803297419541543187217321649043906540983092302130 box22604_11_gram12_run0_eq (box22604_11_gram12_run32_eq)

def box22604_11_gram12 : Tree 12 := .close 47 0x82b7b2a3a253b3825382875185a68296a386a39571949764a8938193b273b382a3527621652173219830b287a2968296a386a27571949764619398639562a362635287327532803297419541543187217321649043906540983092302130
private theorem box22604_11_gram12_checked : box22604_11_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box22604_11_gram12_run (by decide +kernel)

private def box22604_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram11_right.bind (run row22604Orientation.signs 24 0x928698a582a5a263a382a3528532a8909860a2968296a295a09598639562635298328032953192315321502192302130))).map Grid.toRows)
private def box22604_11_gram13_run0 : Option (Grid 12) := box22604_11_gram13_run0Rows.map Grid.ofRows
private theorem box22604_11_gram13_run0_eq : (box22604_11_gram11_right.bind (run row22604Orientation.signs 24 0x928698a582a5a263a382a3528532a8909860a2968296a295a09598639562635298328032953192315321502192302130)) = box22604_11_gram13_run0 := by decide +kernel

private theorem box22604_11_gram13_run : box22604_11_gram11_right.bind (run row22604Orientation.signs 24 0x928698a582a5a263a382a3528532a8909860a2968296a295a09598639562635298328032953192315321502192302130) = box22604_11_gram13_run0 :=
  box22604_11_gram13_run0_eq

def box22604_11_gram13 : Tree 12 := .close 24 0x928698a582a5a263a382a3528532a8909860a2968296a295a09598639562635298328032953192315321502192302130
private theorem box22604_11_gram13_checked : box22604_11_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram13_run (by decide +kernel)

def box22604_11_gram11 : Tree 12 := .split 20 0x80325471954140314390829671949764649098308032403182964391974163904390983092309130 2 3 (28670625906677) box22604_11_gram12 box22604_11_gram13
private theorem box22604_11_gram11_checked : box22604_11_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram11_run box22604_11_gram11_left_eq box22604_11_gram11_right_eq box22604_11_gram12_checked box22604_11_gram13_checked

private def box22604_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram10_right.bind (run row22604Orientation.signs 32 0x912092a6a98698a595a39853a253a3825382a832853285a6a2968296a986a38698a5a25395415431a8904390654085a6a386a395a095a893a352a05295415341543140319510a296a38698634391547163904390983092309130))).map Grid.toRows)
private def box22604_11_gram14_run0 : Option (Grid 12) := box22604_11_gram14_run0Rows.map Grid.ofRows
private theorem box22604_11_gram14_run0_eq : (box22604_11_gram10_right.bind (run row22604Orientation.signs 32 0x912092a6a98698a595a39853a253a3825382a832853285a6a2968296a986a38698a5a25395415431a8904390654085a6a386a395a095a893a352a05295415341543140319510a296a38698634391547163904390983092309130)) = box22604_11_gram14_run0 := by decide +kernel

private def box22604_11_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram14_run0.bind (run row22604Orientation.signs 13 0x912092a6a98698a595a39853a253a3825382a832853285a6a296))).map Grid.toRows)
private def box22604_11_gram14_run32 : Option (Grid 12) := box22604_11_gram14_run32Rows.map Grid.ofRows
private theorem box22604_11_gram14_run32_eq : (box22604_11_gram14_run0.bind (run row22604Orientation.signs 13 0x912092a6a98698a595a39853a253a3825382a832853285a6a296)) = box22604_11_gram14_run32 := by decide +kernel

private theorem box22604_11_gram14_run : box22604_11_gram10_right.bind (run row22604Orientation.signs 45 0x912092a6a98698a595a39853a253a3825382a832853285a6a2968296a986a38698a5a25395415431a8904390654085a6a386a395a095a893a352a05295415341543140319510a296a38698634391547163904390983092309130) = box22604_11_gram14_run32 :=
  run_from_eq row22604Orientation.signs 32 13 0x912092a6a98698a595a39853a253a3825382a832853285a6a2968296a986a38698a5a25395415431a8904390654085a6a386a395a095a893a352a05295415341543140319510a296a38698634391547163904390983092309130 box22604_11_gram14_run0_eq (box22604_11_gram14_run32_eq)

def box22604_11_gram14 : Tree 12 := .close 45 0x912092a6a98698a595a39853a253a3825382a832853285a6a2968296a986a38698a5a25395415431a8904390654085a6a386a395a095a893a352a05295415341543140319510a296a38698634391547163904390983092309130
private theorem box22604_11_gram14_checked : box22604_11_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram10_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram14_run (by decide +kernel)

def box22604_11_gram10 : Tree 12 := .split 14 0xa362a275753273217194913091809863635265408532803250212130 0 9 (43186781831796) box22604_11_gram11 box22604_11_gram14
private theorem box22604_11_gram10_checked : box22604_11_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram10_run box22604_11_gram10_left_eq box22604_11_gram10_right_eq box22604_11_gram11_checked box22604_11_gram14_checked

private def box22604_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram9_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130))).map Grid.toRows)
private def box22604_11_gram15_run0 : Option (Grid 12) := box22604_11_gram15_run0Rows.map Grid.ofRows
private theorem box22604_11_gram15_run0_eq : (box22604_11_gram9_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130)) = box22604_11_gram15_run0 := by decide +kernel

private theorem box22604_11_gram15_run : box22604_11_gram9_right.bind (run row22604Orientation.signs 8 0x53212130532021535032325153212130) = box22604_11_gram15_run0 :=
  box22604_11_gram15_run0_eq

def box22604_11_gram15 : Tree 12 := .close 8 0x53212130532021535032325153212130
private theorem box22604_11_gram15_checked : box22604_11_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram15_run (by decide +kernel)

def box22604_11_gram9 : Tree 12 := .split 3 0x976464906390 2 3 (31845281408256) box22604_11_gram10 box22604_11_gram15
private theorem box22604_11_gram9_checked : box22604_11_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_11_gram9_run box22604_11_gram9_left_eq box22604_11_gram9_right_eq box22604_11_gram10_checked box22604_11_gram15_checked

def box22604_11_gram3 : Tree 12 := .split 1 0x8032 0 9 (37289844689563) box22604_11_gram4 box22604_11_gram9
private theorem box22604_11_gram3_checked : box22604_11_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram3_run box22604_11_gram3_left_eq box22604_11_gram3_right_eq box22604_11_gram4_checked box22604_11_gram9_checked

private def box22604_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_11_gram16_run0 : Option (Grid 12) := box22604_11_gram16_run0Rows.map Grid.ofRows
private theorem box22604_11_gram16_run0_eq : (box22604_11_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_11_gram16_run0 := by decide +kernel

private theorem box22604_11_gram16_run : box22604_11_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_11_gram16_run0 :=
  box22604_11_gram16_run0_eq

def box22604_11_gram16 : Tree 12 := .close 2 0x50212130
private theorem box22604_11_gram16_checked : box22604_11_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram16_run (by decide +kernel)

def box22604_11_gram2 : Tree 12 := .split 0 0x0 2 3 (38194592411415) box22604_11_gram3 box22604_11_gram16
private theorem box22604_11_gram2_checked : box22604_11_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram2_run box22604_11_gram2_left_eq box22604_11_gram2_right_eq box22604_11_gram3_checked box22604_11_gram16_checked

private def box22604_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram1_right.bind (run row22604Orientation.signs 5 0x43919130976464909140))).map Grid.toRows)
private def box22604_11_gram17_run0 : Option (Grid 12) := box22604_11_gram17_run0Rows.map Grid.ofRows
private theorem box22604_11_gram17_run0_eq : (box22604_11_gram1_right.bind (run row22604Orientation.signs 5 0x43919130976464909140)) = box22604_11_gram17_run0 := by decide +kernel

private theorem box22604_11_gram17_run : box22604_11_gram1_right.bind (run row22604Orientation.signs 5 0x43919130976464909140) = box22604_11_gram17_run0 :=
  box22604_11_gram17_run0_eq

private def box22604_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram17_run0 0 0 2 3 (38194592411415) false).map Grid.toRows)
private def box22604_11_gram17_left : Option (Grid 12) := box22604_11_gram17_leftRows.map Grid.ofRows
private theorem box22604_11_gram17_left_eq : splitChild? row22604Orientation.signs box22604_11_gram17_run0 0 0 2 3 (38194592411415) false = box22604_11_gram17_left := by decide +kernel

private def box22604_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram17_run0 0 0 2 3 (38194592411415) true).map Grid.toRows)
private def box22604_11_gram17_right : Option (Grid 12) := box22604_11_gram17_rightRows.map Grid.ofRows
private theorem box22604_11_gram17_right_eq : splitChild? row22604Orientation.signs box22604_11_gram17_run0 0 0 2 3 (38194592411415) true = box22604_11_gram17_right := by decide +kernel

private def box22604_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram17_left.bind (run row22604Orientation.signs 4 0x7194853280322130))).map Grid.toRows)
private def box22604_11_gram18_run0 : Option (Grid 12) := box22604_11_gram18_run0Rows.map Grid.ofRows
private theorem box22604_11_gram18_run0_eq : (box22604_11_gram17_left.bind (run row22604Orientation.signs 4 0x7194853280322130)) = box22604_11_gram18_run0 := by decide +kernel

private theorem box22604_11_gram18_run : box22604_11_gram17_left.bind (run row22604Orientation.signs 4 0x7194853280322130) = box22604_11_gram18_run0 :=
  box22604_11_gram18_run0_eq

private def box22604_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram18_run0 0 0 0 9 (60877593258495) false).map Grid.toRows)
private def box22604_11_gram18_left : Option (Grid 12) := box22604_11_gram18_leftRows.map Grid.ofRows
private theorem box22604_11_gram18_left_eq : splitChild? row22604Orientation.signs box22604_11_gram18_run0 0 0 0 9 (60877593258495) false = box22604_11_gram18_left := by decide +kernel

private def box22604_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram18_run0 0 0 0 9 (60877593258495) true).map Grid.toRows)
private def box22604_11_gram18_right : Option (Grid 12) := box22604_11_gram18_rightRows.map Grid.ofRows
private theorem box22604_11_gram18_right_eq : splitChild? row22604Orientation.signs box22604_11_gram18_run0 0 0 0 9 (60877593258495) true = box22604_11_gram18_right := by decide +kernel

private def box22604_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram18_left.bind (run row22604Orientation.signs 9 0x54719541a275719497647532502164909130))).map Grid.toRows)
private def box22604_11_gram19_run0 : Option (Grid 12) := box22604_11_gram19_run0Rows.map Grid.ofRows
private theorem box22604_11_gram19_run0_eq : (box22604_11_gram18_left.bind (run row22604Orientation.signs 9 0x54719541a275719497647532502164909130)) = box22604_11_gram19_run0 := by decide +kernel

private theorem box22604_11_gram19_run : box22604_11_gram18_left.bind (run row22604Orientation.signs 9 0x54719541a275719497647532502164909130) = box22604_11_gram19_run0 :=
  box22604_11_gram19_run0_eq

private def box22604_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram19_run0 0 0 2 3 (31845281408256) false).map Grid.toRows)
private def box22604_11_gram19_left : Option (Grid 12) := box22604_11_gram19_leftRows.map Grid.ofRows
private theorem box22604_11_gram19_left_eq : splitChild? row22604Orientation.signs box22604_11_gram19_run0 0 0 2 3 (31845281408256) false = box22604_11_gram19_left := by decide +kernel

private def box22604_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_11_gram19_run0 0 0 2 3 (31845281408256) true).map Grid.toRows)
private def box22604_11_gram19_right : Option (Grid 12) := box22604_11_gram19_rightRows.map Grid.ofRows
private theorem box22604_11_gram19_right_eq : splitChild? row22604Orientation.signs box22604_11_gram19_run0 0 0 2 3 (31845281408256) true = box22604_11_gram19_right := by decide +kernel

private def box22604_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram19_left.bind (run row22604Orientation.signs 32 0xa953a382a8329531a285a25382535382a83285a6a386a395a8906540a095a352a0529531403143909540a296a275a362635298328532753280327341534154319231403150214390654092302130))).map Grid.toRows)
private def box22604_11_gram20_run0 : Option (Grid 12) := box22604_11_gram20_run0Rows.map Grid.ofRows
private theorem box22604_11_gram20_run0_eq : (box22604_11_gram19_left.bind (run row22604Orientation.signs 32 0xa953a382a8329531a285a25382535382a83285a6a386a395a8906540a095a352a0529531403143909540a296a275a362635298328532753280327341534154319231403150214390654092302130)) = box22604_11_gram20_run0 := by decide +kernel

private def box22604_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram20_run0.bind (run row22604Orientation.signs 7 0xa953a382a8329531a285a2538253))).map Grid.toRows)
private def box22604_11_gram20_run32 : Option (Grid 12) := box22604_11_gram20_run32Rows.map Grid.ofRows
private theorem box22604_11_gram20_run32_eq : (box22604_11_gram20_run0.bind (run row22604Orientation.signs 7 0xa953a382a8329531a285a2538253)) = box22604_11_gram20_run32 := by decide +kernel

private theorem box22604_11_gram20_run : box22604_11_gram19_left.bind (run row22604Orientation.signs 39 0xa953a382a8329531a285a25382535382a83285a6a386a395a8906540a095a352a0529531403143909540a296a275a362635298328532753280327341534154319231403150214390654092302130) = box22604_11_gram20_run32 :=
  run_from_eq row22604Orientation.signs 32 7 0xa953a382a8329531a285a25382535382a83285a6a386a395a8906540a095a352a0529531403143909540a296a275a362635298328532753280327341534154319231403150214390654092302130 box22604_11_gram20_run0_eq (box22604_11_gram20_run32_eq)

def box22604_11_gram20 : Tree 12 := .close 39 0xa953a382a8329531a285a25382535382a83285a6a386a395a8906540a095a352a0529531403143909540a296a275a362635298328532753280327341534154319231403150214390654092302130
private theorem box22604_11_gram20_checked : box22604_11_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box22604_11_gram20_run (by decide +kernel)

private def box22604_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram19_right.bind (run row22604Orientation.signs 7 0x5321213053202153325153212130))).map Grid.toRows)
private def box22604_11_gram21_run0 : Option (Grid 12) := box22604_11_gram21_run0Rows.map Grid.ofRows
private theorem box22604_11_gram21_run0_eq : (box22604_11_gram19_right.bind (run row22604Orientation.signs 7 0x5321213053202153325153212130)) = box22604_11_gram21_run0 := by decide +kernel

private theorem box22604_11_gram21_run : box22604_11_gram19_right.bind (run row22604Orientation.signs 7 0x5321213053202153325153212130) = box22604_11_gram21_run0 :=
  box22604_11_gram21_run0_eq

def box22604_11_gram21 : Tree 12 := .close 7 0x5321213053202153325153212130
private theorem box22604_11_gram21_checked : box22604_11_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram21_run (by decide +kernel)

def box22604_11_gram19 : Tree 12 := .split 9 0x54719541a275719497647532502164909130 2 3 (31845281408256) box22604_11_gram20 box22604_11_gram21
private theorem box22604_11_gram19_checked : box22604_11_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram19_run box22604_11_gram19_left_eq box22604_11_gram19_right_eq box22604_11_gram20_checked box22604_11_gram21_checked

private def box22604_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram18_right.bind (run row22604Orientation.signs 32 0xa283a2538253a83285a6a386a395a3526352954153415431a8904390a3606540a095a2756352a0527532547195417341543140315021a296a275719421537532439154714351974173416490639043909860654092309130))).map Grid.toRows)
private def box22604_11_gram22_run0 : Option (Grid 12) := box22604_11_gram22_run0Rows.map Grid.ofRows
private theorem box22604_11_gram22_run0_eq : (box22604_11_gram18_right.bind (run row22604Orientation.signs 32 0xa283a2538253a83285a6a386a395a3526352954153415431a8904390a3606540a095a2756352a0527532547195417341543140315021a296a275719421537532439154714351974173416490639043909860654092309130)) = box22604_11_gram22_run0 := by decide +kernel

private def box22604_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram22_run0.bind (run row22604Orientation.signs 12 0xa283a2538253a83285a6a386a395a3526352954153415431))).map Grid.toRows)
private def box22604_11_gram22_run32 : Option (Grid 12) := box22604_11_gram22_run32Rows.map Grid.ofRows
private theorem box22604_11_gram22_run32_eq : (box22604_11_gram22_run0.bind (run row22604Orientation.signs 12 0xa283a2538253a83285a6a386a395a3526352954153415431)) = box22604_11_gram22_run32 := by decide +kernel

private theorem box22604_11_gram22_run : box22604_11_gram18_right.bind (run row22604Orientation.signs 44 0xa283a2538253a83285a6a386a395a3526352954153415431a8904390a3606540a095a2756352a0527532547195417341543140315021a296a275719421537532439154714351974173416490639043909860654092309130) = box22604_11_gram22_run32 :=
  run_from_eq row22604Orientation.signs 32 12 0xa283a2538253a83285a6a386a395a3526352954153415431a8904390a3606540a095a2756352a0527532547195417341543140315021a296a275719421537532439154714351974173416490639043909860654092309130 box22604_11_gram22_run0_eq (box22604_11_gram22_run32_eq)

def box22604_11_gram22 : Tree 12 := .close 44 0xa283a2538253a83285a6a386a395a3526352954153415431a8904390a3606540a095a2756352a0527532547195417341543140315021a296a275719421537532439154714351974173416490639043909860654092309130
private theorem box22604_11_gram22_checked : box22604_11_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram22_run (by decide +kernel)

def box22604_11_gram18 : Tree 12 := .split 4 0x7194853280322130 0 9 (60877593258495) box22604_11_gram19 box22604_11_gram22
private theorem box22604_11_gram18_checked : box22604_11_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram18_run box22604_11_gram18_left_eq box22604_11_gram18_right_eq box22604_11_gram19_checked box22604_11_gram22_checked

private def box22604_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram17_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_11_gram23_run0 : Option (Grid 12) := box22604_11_gram23_run0Rows.map Grid.ofRows
private theorem box22604_11_gram23_run0_eq : (box22604_11_gram17_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_11_gram23_run0 := by decide +kernel

private theorem box22604_11_gram23_run : box22604_11_gram17_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_11_gram23_run0 :=
  box22604_11_gram23_run0_eq

def box22604_11_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_11_gram23_checked : box22604_11_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram23_run (by decide +kernel)

def box22604_11_gram17 : Tree 12 := .split 5 0x43919130976464909140 2 3 (38194592411415) box22604_11_gram18 box22604_11_gram23
private theorem box22604_11_gram17_checked : box22604_11_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_11_gram17_run box22604_11_gram17_left_eq box22604_11_gram17_right_eq box22604_11_gram18_checked box22604_11_gram23_checked

def box22604_11_gram1 : Tree 12 := .split 0 0x0 0 9 (49083718974029) box22604_11_gram2 box22604_11_gram17
private theorem box22604_11_gram1_checked : box22604_11_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_11_gram1_run box22604_11_gram1_left_eq box22604_11_gram1_right_eq box22604_11_gram2_checked box22604_11_gram17_checked

private def box22604_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_11_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_11_gram24_run0 : Option (Grid 12) := box22604_11_gram24_run0Rows.map Grid.ofRows
private theorem box22604_11_gram24_run0_eq : (box22604_11_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_11_gram24_run0 := by decide +kernel

private theorem box22604_11_gram24_run : box22604_11_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_11_gram24_run0 :=
  box22604_11_gram24_run0_eq

def box22604_11_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_11_gram24_checked : box22604_11_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_11_gram24_run (by decide +kernel)

def box22604_11_gram0 : Tree 12 := .split 12 0x21535471321071542153a8b2738254717351853132802130 2 3 (50893214417732) box22604_11_gram1 box22604_11_gram24
private theorem box22604_11_gram0_checked : box22604_11_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_11_start = true :=
  Tree.checkToFrom_split_eq box22604_11_gram0_run box22604_11_gram0_left_eq box22604_11_gram0_right_eq box22604_11_gram1_checked box22604_11_gram24_checked

def box22604_11 : CoherenceTree 12 := .box box22604_11_gram0

theorem box22604_11_checked : box22604_11.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box22604_11_gram0)
    box22604_11_start_eq box22604_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
