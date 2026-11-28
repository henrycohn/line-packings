module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part63.Row18679Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18679 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18679_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18679Pattern row18679Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box18679_2_start : Option (Grid 12) := box18679_2_startRows.map Grid.ofRows
private theorem box18679_2_start_eq : (some (angleStart row18679Pattern row18679Cuts (204526754952379, 204896190859312))) = box18679_2_start := by decide +kernel

private def box18679_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_start.bind (run row18679Orientation.signs 23 0x82b69284864282408230321021532130321021532130321091742153743021303210b49821536351325143802130))).map Grid.toRows)
private def box18679_2_gram0_run0 : Option (Grid 12) := box18679_2_gram0_run0Rows.map Grid.ofRows
private theorem box18679_2_gram0_run0_eq : (box18679_2_start.bind (run row18679Orientation.signs 23 0x82b69284864282408230321021532130321021532130321091742153743021303210b49821536351325143802130)) = box18679_2_gram0_run0 := by decide +kernel

private theorem box18679_2_gram0_run : box18679_2_start.bind (run row18679Orientation.signs 23 0x82b69284864282408230321021532130321021532130321091742153743021303210b49821536351325143802130) = box18679_2_gram0_run0 :=
  box18679_2_gram0_run0_eq

private def box18679_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram0_run0 0 0 3 9 (-110324860391599) false).map Grid.toRows)
private def box18679_2_gram0_left : Option (Grid 12) := box18679_2_gram0_leftRows.map Grid.ofRows
private theorem box18679_2_gram0_left_eq : splitChild? row18679Orientation.signs box18679_2_gram0_run0 0 0 3 9 (-110324860391599) false = box18679_2_gram0_left := by decide +kernel

private def box18679_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram0_run0 0 0 3 9 (-110324860391599) true).map Grid.toRows)
private def box18679_2_gram0_right : Option (Grid 12) := box18679_2_gram0_rightRows.map Grid.ofRows
private theorem box18679_2_gram0_right_eq : splitChild? row18679Orientation.signs box18679_2_gram0_run0 0 0 3 9 (-110324860391599) true = box18679_2_gram0_right := by decide +kernel

private def box18679_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram0_left.bind (run row18679Orientation.signs 5 0x43212130639743979083))).map Grid.toRows)
private def box18679_2_gram1_run0 : Option (Grid 12) := box18679_2_gram1_run0Rows.map Grid.ofRows
private theorem box18679_2_gram1_run0_eq : (box18679_2_gram0_left.bind (run row18679Orientation.signs 5 0x43212130639743979083)) = box18679_2_gram1_run0 := by decide +kernel

private theorem box18679_2_gram1_run : box18679_2_gram0_left.bind (run row18679Orientation.signs 5 0x43212130639743979083) = box18679_2_gram1_run0 :=
  box18679_2_gram1_run0_eq

private def box18679_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram1_run0 0 0 3 9 (-157610525625456) false).map Grid.toRows)
private def box18679_2_gram1_left : Option (Grid 12) := box18679_2_gram1_leftRows.map Grid.ofRows
private theorem box18679_2_gram1_left_eq : splitChild? row18679Orientation.signs box18679_2_gram1_run0 0 0 3 9 (-157610525625456) false = box18679_2_gram1_left := by decide +kernel

private def box18679_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram1_run0 0 0 3 9 (-157610525625456) true).map Grid.toRows)
private def box18679_2_gram1_right : Option (Grid 12) := box18679_2_gram1_rightRows.map Grid.ofRows
private theorem box18679_2_gram1_right_eq : splitChild? row18679Orientation.signs box18679_2_gram1_run0 0 0 3 9 (-157610525625456) true = box18679_2_gram1_right := by decide +kernel

private def box18679_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram1_left.bind (run row18679Orientation.signs 17 0xb962b93293b192b1b391b291b9619261b32132409130b3984398b198819391839083))).map Grid.toRows)
private def box18679_2_gram2_run0 : Option (Grid 12) := box18679_2_gram2_run0Rows.map Grid.ofRows
private theorem box18679_2_gram2_run0_eq : (box18679_2_gram1_left.bind (run row18679Orientation.signs 17 0xb962b93293b192b1b391b291b9619261b32132409130b3984398b198819391839083)) = box18679_2_gram2_run0 := by decide +kernel

private theorem box18679_2_gram2_run : box18679_2_gram1_left.bind (run row18679Orientation.signs 17 0xb962b93293b192b1b391b291b9619261b32132409130b3984398b198819391839083) = box18679_2_gram2_run0 :=
  box18679_2_gram2_run0_eq

def box18679_2_gram2 : Tree 12 := .close 17 0xb962b93293b192b1b391b291b9619261b32132409130b3984398b198819391839083
private theorem box18679_2_gram2_checked : box18679_2_gram2.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box18679_2_gram2_run (by decide +kernel)

private theorem box18679_2_gram3_run : box18679_2_gram1_right.bind (run row18679Orientation.signs 0 0x0) = box18679_2_gram1_right :=
  run_from_zero row18679Orientation.signs 0 box18679_2_gram1_right

private def box18679_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram1_right 0 0 3 4 (84726177645774) false).map Grid.toRows)
private def box18679_2_gram3_left : Option (Grid 12) := box18679_2_gram3_leftRows.map Grid.ofRows
private theorem box18679_2_gram3_left_eq : splitChild? row18679Orientation.signs box18679_2_gram1_right 0 0 3 4 (84726177645774) false = box18679_2_gram3_left := by decide +kernel

private def box18679_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram1_right 0 0 3 4 (84726177645774) true).map Grid.toRows)
private def box18679_2_gram3_right : Option (Grid 12) := box18679_2_gram3_rightRows.map Grid.ofRows
private theorem box18679_2_gram3_right_eq : splitChild? row18679Orientation.signs box18679_2_gram1_right 0 0 3 4 (84726177645774) true = box18679_2_gram3_right := by decide +kernel

private def box18679_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram3_left.bind (run row18679Orientation.signs 32 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380824032402130b598b084864295326532b061954185414031438082403240b19860848243814380438642543291324031438082403240b1848243814380434031))).map Grid.toRows)
private def box18679_2_gram4_run0 : Option (Grid 12) := box18679_2_gram4_run0Rows.map Grid.ofRows
private theorem box18679_2_gram4_run0_eq : (box18679_2_gram3_left.bind (run row18679Orientation.signs 32 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380824032402130b598b084864295326532b061954185414031438082403240b19860848243814380438642543291324031438082403240b1848243814380434031)) = box18679_2_gram4_run0 := by decide +kernel

private def box18679_2_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram4_run0.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380))).map Grid.toRows)
private def box18679_2_gram4_run32 : Option (Grid 12) := box18679_2_gram4_run32Rows.map Grid.ofRows
private theorem box18679_2_gram4_run32_eq : (box18679_2_gram4_run0.bind (run row18679Orientation.signs 30 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380)) = box18679_2_gram4_run32 := by decide +kernel

private theorem box18679_2_gram4_run : box18679_2_gram3_left.bind (run row18679Orientation.signs 62 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380824032402130b598b084864295326532b061954185414031438082403240b19860848243814380438642543291324031438082403240b1848243814380434031) = box18679_2_gram4_run32 :=
  run_from_eq row18679Orientation.signs 32 30 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380824032402130b598b084864295326532b061954185414031438082403240b19860848243814380438642543291324031438082403240b1848243814380434031 box18679_2_gram4_run0_eq (box18679_2_gram4_run32_eq)

def box18679_2_gram4 : Tree 12 := .close 62 0xb480b420b298b09882b6b0626052b2914031502143809130213090b8b198908460848043b0626052864291324031502182b6b2659284608421534380824032402130b598b084864295326532b061954185414031438082403240b19860848243814380438642543291324031438082403240b1848243814380434031
private theorem box18679_2_gram4_checked : box18679_2_gram4.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box18679_2_gram4_run (by decide +kernel)

private def box18679_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram3_right.bind (run row18679Orientation.signs 16 0x8432324143214280213082b992b8b29882b6b296928486428240324042314031))).map Grid.toRows)
private def box18679_2_gram5_run0 : Option (Grid 12) := box18679_2_gram5_run0Rows.map Grid.ofRows
private theorem box18679_2_gram5_run0_eq : (box18679_2_gram3_right.bind (run row18679Orientation.signs 16 0x8432324143214280213082b992b8b29882b6b296928486428240324042314031)) = box18679_2_gram5_run0 := by decide +kernel

private theorem box18679_2_gram5_run : box18679_2_gram3_right.bind (run row18679Orientation.signs 16 0x8432324143214280213082b992b8b29882b6b296928486428240324042314031) = box18679_2_gram5_run0 :=
  box18679_2_gram5_run0_eq

def box18679_2_gram5 : Tree 12 := .close 16 0x8432324143214280213082b992b8b29882b6b296928486428240324042314031
private theorem box18679_2_gram5_checked : box18679_2_gram5.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box18679_2_gram5_run (by decide +kernel)

def box18679_2_gram3 : Tree 12 := .split 0 0x0 3 4 (84726177645774) box18679_2_gram4 box18679_2_gram5
private theorem box18679_2_gram3_checked : box18679_2_gram3.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box18679_2_gram3_run box18679_2_gram3_left_eq box18679_2_gram3_right_eq box18679_2_gram4_checked box18679_2_gram5_checked

def box18679_2_gram1 : Tree 12 := .split 5 0x43212130639743979083 3 9 (-157610525625456) box18679_2_gram2 box18679_2_gram3
private theorem box18679_2_gram1_checked : box18679_2_gram1.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box18679_2_gram1_run box18679_2_gram1_left_eq box18679_2_gram1_right_eq box18679_2_gram2_checked box18679_2_gram3_checked

private def box18679_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram0_right.bind (run row18679Orientation.signs 12 0x321021532130321021532130321021532130321021532130))).map Grid.toRows)
private def box18679_2_gram6_run0 : Option (Grid 12) := box18679_2_gram6_run0Rows.map Grid.ofRows
private theorem box18679_2_gram6_run0_eq : (box18679_2_gram0_right.bind (run row18679Orientation.signs 12 0x321021532130321021532130321021532130321021532130)) = box18679_2_gram6_run0 := by decide +kernel

private theorem box18679_2_gram6_run : box18679_2_gram0_right.bind (run row18679Orientation.signs 12 0x321021532130321021532130321021532130321021532130) = box18679_2_gram6_run0 :=
  box18679_2_gram6_run0_eq

private def box18679_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram6_run0 0 0 3 4 (123574500143394) false).map Grid.toRows)
private def box18679_2_gram6_left : Option (Grid 12) := box18679_2_gram6_leftRows.map Grid.ofRows
private theorem box18679_2_gram6_left_eq : splitChild? row18679Orientation.signs box18679_2_gram6_run0 0 0 3 4 (123574500143394) false = box18679_2_gram6_left := by decide +kernel

private def box18679_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram6_run0 0 0 3 4 (123574500143394) true).map Grid.toRows)
private def box18679_2_gram6_right : Option (Grid 12) := box18679_2_gram6_rightRows.map Grid.ofRows
private theorem box18679_2_gram6_right_eq : splitChild? row18679Orientation.signs box18679_2_gram6_run0 0 0 3 4 (123574500143394) true = box18679_2_gram6_right := by decide +kernel

private def box18679_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram6_left.bind (run row18679Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18679_2_gram7_run0 : Option (Grid 12) := box18679_2_gram7_run0Rows.map Grid.ofRows
private theorem box18679_2_gram7_run0_eq : (box18679_2_gram6_left.bind (run row18679Orientation.signs 1 0x8143)) = box18679_2_gram7_run0 := by decide +kernel

private theorem box18679_2_gram7_run : box18679_2_gram6_left.bind (run row18679Orientation.signs 1 0x8143) = box18679_2_gram7_run0 :=
  box18679_2_gram7_run0_eq

private def box18679_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram7_run0 0 0 3 9 (-63039195157743) false).map Grid.toRows)
private def box18679_2_gram7_left : Option (Grid 12) := box18679_2_gram7_leftRows.map Grid.ofRows
private theorem box18679_2_gram7_left_eq : splitChild? row18679Orientation.signs box18679_2_gram7_run0 0 0 3 9 (-63039195157743) false = box18679_2_gram7_left := by decide +kernel

private def box18679_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram7_run0 0 0 3 9 (-63039195157743) true).map Grid.toRows)
private def box18679_2_gram7_right : Option (Grid 12) := box18679_2_gram7_rightRows.map Grid.ofRows
private theorem box18679_2_gram7_right_eq : splitChild? row18679Orientation.signs box18679_2_gram7_run0 0 0 3 9 (-63039195157743) true = box18679_2_gram7_right := by decide +kernel

private def box18679_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram7_left.bind (run row18679Orientation.signs 2 0x82b6b293))).map Grid.toRows)
private def box18679_2_gram8_run0 : Option (Grid 12) := box18679_2_gram8_run0Rows.map Grid.ofRows
private theorem box18679_2_gram8_run0_eq : (box18679_2_gram7_left.bind (run row18679Orientation.signs 2 0x82b6b293)) = box18679_2_gram8_run0 := by decide +kernel

private theorem box18679_2_gram8_run : box18679_2_gram7_left.bind (run row18679Orientation.signs 2 0x82b6b293) = box18679_2_gram8_run0 :=
  box18679_2_gram8_run0_eq

private def box18679_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram8_run0 0 0 3 4 (82913654785435) false).map Grid.toRows)
private def box18679_2_gram8_left : Option (Grid 12) := box18679_2_gram8_leftRows.map Grid.ofRows
private theorem box18679_2_gram8_left_eq : splitChild? row18679Orientation.signs box18679_2_gram8_run0 0 0 3 4 (82913654785435) false = box18679_2_gram8_left := by decide +kernel

private def box18679_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18679Orientation.signs box18679_2_gram8_run0 0 0 3 4 (82913654785435) true).map Grid.toRows)
private def box18679_2_gram8_right : Option (Grid 12) := box18679_2_gram8_rightRows.map Grid.ofRows
private theorem box18679_2_gram8_right_eq : splitChild? row18679Orientation.signs box18679_2_gram8_run0 0 0 3 4 (82913654785435) true = box18679_2_gram8_right := by decide +kernel

private def box18679_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram8_left.bind (run row18679Orientation.signs 15 0x9642428082b992b8b29882b6b29392636321824032402130634140313240))).map Grid.toRows)
private def box18679_2_gram9_run0 : Option (Grid 12) := box18679_2_gram9_run0Rows.map Grid.ofRows
private theorem box18679_2_gram9_run0_eq : (box18679_2_gram8_left.bind (run row18679Orientation.signs 15 0x9642428082b992b8b29882b6b29392636321824032402130634140313240)) = box18679_2_gram9_run0 := by decide +kernel

private theorem box18679_2_gram9_run : box18679_2_gram8_left.bind (run row18679Orientation.signs 15 0x9642428082b992b8b29882b6b29392636321824032402130634140313240) = box18679_2_gram9_run0 :=
  box18679_2_gram9_run0_eq

def box18679_2_gram9 : Tree 12 := .close 15 0x9642428082b992b8b29882b6b29392636321824032402130634140313240
private theorem box18679_2_gram9_checked : box18679_2_gram9.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box18679_2_gram9_run (by decide +kernel)

private def box18679_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram8_right.bind (run row18679Orientation.signs 16 0x42314280213082b992b8b29882b6b29392636342824032406384864242314031))).map Grid.toRows)
private def box18679_2_gram10_run0 : Option (Grid 12) := box18679_2_gram10_run0Rows.map Grid.ofRows
private theorem box18679_2_gram10_run0_eq : (box18679_2_gram8_right.bind (run row18679Orientation.signs 16 0x42314280213082b992b8b29882b6b29392636342824032406384864242314031)) = box18679_2_gram10_run0 := by decide +kernel

private theorem box18679_2_gram10_run : box18679_2_gram8_right.bind (run row18679Orientation.signs 16 0x42314280213082b992b8b29882b6b29392636342824032406384864242314031) = box18679_2_gram10_run0 :=
  box18679_2_gram10_run0_eq

def box18679_2_gram10 : Tree 12 := .close 16 0x42314280213082b992b8b29882b6b29392636342824032406384864242314031
private theorem box18679_2_gram10_checked : box18679_2_gram10.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box18679_2_gram10_run (by decide +kernel)

def box18679_2_gram8 : Tree 12 := .split 2 0x82b6b293 3 4 (82913654785435) box18679_2_gram9 box18679_2_gram10
private theorem box18679_2_gram8_checked : box18679_2_gram8.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box18679_2_gram8_run box18679_2_gram8_left_eq box18679_2_gram8_right_eq box18679_2_gram9_checked box18679_2_gram10_checked

private def box18679_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram7_right.bind (run row18679Orientation.signs 15 0x9251954192415431423153214321213032b992b8b398b29882b6b2939183))).map Grid.toRows)
private def box18679_2_gram11_run0 : Option (Grid 12) := box18679_2_gram11_run0Rows.map Grid.ofRows
private theorem box18679_2_gram11_run0_eq : (box18679_2_gram7_right.bind (run row18679Orientation.signs 15 0x9251954192415431423153214321213032b992b8b398b29882b6b2939183)) = box18679_2_gram11_run0 := by decide +kernel

private theorem box18679_2_gram11_run : box18679_2_gram7_right.bind (run row18679Orientation.signs 15 0x9251954192415431423153214321213032b992b8b398b29882b6b2939183) = box18679_2_gram11_run0 :=
  box18679_2_gram11_run0_eq

def box18679_2_gram11 : Tree 12 := .close 15 0x9251954192415431423153214321213032b992b8b398b29882b6b2939183
private theorem box18679_2_gram11_checked : box18679_2_gram11.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box18679_2_gram11_run (by decide +kernel)

def box18679_2_gram7 : Tree 12 := .split 1 0x8143 3 9 (-63039195157743) box18679_2_gram8 box18679_2_gram11
private theorem box18679_2_gram7_checked : box18679_2_gram7.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box18679_2_gram7_run box18679_2_gram7_left_eq box18679_2_gram7_right_eq box18679_2_gram8_checked box18679_2_gram11_checked

private def box18679_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18679_2_gram6_right.bind (run row18679Orientation.signs 6 0xb29882b6b296926486424231))).map Grid.toRows)
private def box18679_2_gram12_run0 : Option (Grid 12) := box18679_2_gram12_run0Rows.map Grid.ofRows
private theorem box18679_2_gram12_run0_eq : (box18679_2_gram6_right.bind (run row18679Orientation.signs 6 0xb29882b6b296926486424231)) = box18679_2_gram12_run0 := by decide +kernel

private theorem box18679_2_gram12_run : box18679_2_gram6_right.bind (run row18679Orientation.signs 6 0xb29882b6b296926486424231) = box18679_2_gram12_run0 :=
  box18679_2_gram12_run0_eq

def box18679_2_gram12 : Tree 12 := .close 6 0xb29882b6b296926486424231
private theorem box18679_2_gram12_checked : box18679_2_gram12.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box18679_2_gram12_run (by decide +kernel)

def box18679_2_gram6 : Tree 12 := .split 12 0x321021532130321021532130321021532130321021532130 3 4 (123574500143394) box18679_2_gram7 box18679_2_gram12
private theorem box18679_2_gram6_checked : box18679_2_gram6.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box18679_2_gram6_run box18679_2_gram6_left_eq box18679_2_gram6_right_eq box18679_2_gram7_checked box18679_2_gram12_checked

def box18679_2_gram0 : Tree 12 := .split 23 0x82b69284864282408230321021532130321021532130321091742153743021303210b49821536351325143802130 3 9 (-110324860391599) box18679_2_gram1 box18679_2_gram6
private theorem box18679_2_gram0_checked : box18679_2_gram0.checkToFrom row18679Orientation.signs (fun _ => false) box18679_2_start = true :=
  Tree.checkToFrom_split_eq box18679_2_gram0_run box18679_2_gram0_left_eq box18679_2_gram0_right_eq box18679_2_gram1_checked box18679_2_gram6_checked

def box18679_2 : CoherenceTree 12 := .box box18679_2_gram0

theorem box18679_2_checked : box18679_2.withAngles row18679Pattern row18679Orientation.signs row18679Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18679Pattern) (s := row18679Orientation.signs) (cuts := row18679Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box18679_2_gram0)
    box18679_2_start_eq box18679_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
