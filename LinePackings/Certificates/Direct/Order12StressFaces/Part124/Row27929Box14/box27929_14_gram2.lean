module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_14_gram2_run : box27929_14_gram1_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram1_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram1_left

private def box27929_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram1_left 0 0 3 7 (77740127095028) false).map Grid.toRows)
private def box27929_14_gram2_left : Option (Grid 12) := box27929_14_gram2_leftRows.map Grid.ofRows
private theorem box27929_14_gram2_left_eq : splitChild? row27929Orientation.signs box27929_14_gram1_left 0 0 3 7 (77740127095028) false = box27929_14_gram2_left := by decide +kernel

private def box27929_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram1_left 0 0 3 7 (77740127095028) true).map Grid.toRows)
private def box27929_14_gram2_right : Option (Grid 12) := box27929_14_gram2_rightRows.map Grid.ofRows
private theorem box27929_14_gram2_right_eq : splitChild? row27929Orientation.signs box27929_14_gram1_left 0 0 3 7 (77740127095028) true = box27929_14_gram2_right := by decide +kernel

private def box27929_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram2_left.bind (run row27929Orientation.signs 1 0x75b3))).map Grid.toRows)
private def box27929_14_gram3_run0 : Option (Grid 12) := box27929_14_gram3_run0Rows.map Grid.ofRows
private theorem box27929_14_gram3_run0_eq : (box27929_14_gram2_left.bind (run row27929Orientation.signs 1 0x75b3)) = box27929_14_gram3_run0 := by decide +kernel

private theorem box27929_14_gram3_run : box27929_14_gram2_left.bind (run row27929Orientation.signs 1 0x75b3) = box27929_14_gram3_run0 :=
  box27929_14_gram3_run0_eq

private def box27929_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram3_run0 0 0 0 7 (73676652303603) false).map Grid.toRows)
private def box27929_14_gram3_left : Option (Grid 12) := box27929_14_gram3_leftRows.map Grid.ofRows
private theorem box27929_14_gram3_left_eq : splitChild? row27929Orientation.signs box27929_14_gram3_run0 0 0 0 7 (73676652303603) false = box27929_14_gram3_left := by decide +kernel

private def box27929_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram3_run0 0 0 0 7 (73676652303603) true).map Grid.toRows)
private def box27929_14_gram3_right : Option (Grid 12) := box27929_14_gram3_rightRows.map Grid.ofRows
private theorem box27929_14_gram3_right_eq : splitChild? row27929Orientation.signs box27929_14_gram3_run0 0 0 0 7 (73676652303603) true = box27929_14_gram3_right := by decide +kernel

private def box27929_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram3_left.bind (run row27929Orientation.signs 6 0x213032102130321021303270))).map Grid.toRows)
private def box27929_14_gram4_run0 : Option (Grid 12) := box27929_14_gram4_run0Rows.map Grid.ofRows
private theorem box27929_14_gram4_run0_eq : (box27929_14_gram3_left.bind (run row27929Orientation.signs 6 0x213032102130321021303270)) = box27929_14_gram4_run0 := by decide +kernel

private theorem box27929_14_gram4_run : box27929_14_gram3_left.bind (run row27929Orientation.signs 6 0x213032102130321021303270) = box27929_14_gram4_run0 :=
  box27929_14_gram4_run0_eq

private def box27929_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram4_run0 0 0 3 7 (55747005335960) false).map Grid.toRows)
private def box27929_14_gram4_left : Option (Grid 12) := box27929_14_gram4_leftRows.map Grid.ofRows
private theorem box27929_14_gram4_left_eq : splitChild? row27929Orientation.signs box27929_14_gram4_run0 0 0 3 7 (55747005335960) false = box27929_14_gram4_left := by decide +kernel

private def box27929_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram4_run0 0 0 3 7 (55747005335960) true).map Grid.toRows)
private def box27929_14_gram4_right : Option (Grid 12) := box27929_14_gram4_rightRows.map Grid.ofRows
private theorem box27929_14_gram4_right_eq : splitChild? row27929Orientation.signs box27929_14_gram4_run0 0 0 3 7 (55747005335960) true = box27929_14_gram4_right := by decide +kernel

private def box27929_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram4_left.bind (run row27929Orientation.signs 13 0x64a8a59695738621951075b38093617390738073507382717130))).map Grid.toRows)
private def box27929_14_gram5_run0 : Option (Grid 12) := box27929_14_gram5_run0Rows.map Grid.ofRows
private theorem box27929_14_gram5_run0_eq : (box27929_14_gram4_left.bind (run row27929Orientation.signs 13 0x64a8a59695738621951075b38093617390738073507382717130)) = box27929_14_gram5_run0 := by decide +kernel

private theorem box27929_14_gram5_run : box27929_14_gram4_left.bind (run row27929Orientation.signs 13 0x64a8a59695738621951075b38093617390738073507382717130) = box27929_14_gram5_run0 :=
  box27929_14_gram5_run0_eq

private def box27929_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram5_run0 0 0 0 7 (57919622554664) false).map Grid.toRows)
private def box27929_14_gram5_left : Option (Grid 12) := box27929_14_gram5_leftRows.map Grid.ofRows
private theorem box27929_14_gram5_left_eq : splitChild? row27929Orientation.signs box27929_14_gram5_run0 0 0 0 7 (57919622554664) false = box27929_14_gram5_left := by decide +kernel

private def box27929_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram5_run0 0 0 0 7 (57919622554664) true).map Grid.toRows)
private def box27929_14_gram5_right : Option (Grid 12) := box27929_14_gram5_rightRows.map Grid.ofRows
private theorem box27929_14_gram5_right_eq : splitChild? row27929Orientation.signs box27929_14_gram5_run0 0 0 0 7 (57919622554664) true = box27929_14_gram5_right := by decide +kernel

private def box27929_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram5_left.bind (run row27929Orientation.signs 11 0x94a6648585a485715471753186219470827071309720))).map Grid.toRows)
private def box27929_14_gram6_run0 : Option (Grid 12) := box27929_14_gram6_run0Rows.map Grid.ofRows
private theorem box27929_14_gram6_run0_eq : (box27929_14_gram5_left.bind (run row27929Orientation.signs 11 0x94a6648585a485715471753186219470827071309720)) = box27929_14_gram6_run0 := by decide +kernel

private theorem box27929_14_gram6_run : box27929_14_gram5_left.bind (run row27929Orientation.signs 11 0x94a6648585a485715471753186219470827071309720) = box27929_14_gram6_run0 :=
  box27929_14_gram6_run0_eq

def box27929_14_gram6 : Tree 12 := .close 11 0x94a6648585a485715471753186219470827071309720
private theorem box27929_14_gram6_checked : box27929_14_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram6_run (by decide +kernel)

private def box27929_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram5_right.bind (run row27929Orientation.signs 32 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a596648585a4617475b395735073526361327681403186215321947043702130951054a8617475b361735073526376818571547153714371827175314031437032707130))).map Grid.toRows)
private def box27929_14_gram7_run0 : Option (Grid 12) := box27929_14_gram7_run0Rows.map Grid.ofRows
private theorem box27929_14_gram7_run0_eq : (box27929_14_gram5_right.bind (run row27929Orientation.signs 32 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a596648585a4617475b395735073526361327681403186215321947043702130951054a8617475b361735073526376818571547153714371827175314031437032707130)) = box27929_14_gram7_run0 := by decide +kernel

private def box27929_14_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram7_run0.bind (run row27929Orientation.signs 32 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a5966485))).map Grid.toRows)
private def box27929_14_gram7_run32 : Option (Grid 12) := box27929_14_gram7_run32Rows.map Grid.ofRows
private theorem box27929_14_gram7_run32_eq : (box27929_14_gram7_run0.bind (run row27929Orientation.signs 32 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a5966485)) = box27929_14_gram7_run32 := by decide +kernel

private def box27929_14_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram7_run32.bind (run row27929Orientation.signs 6 0x7651764164a994a6648585a4))).map Grid.toRows)
private def box27929_14_gram7_run64 : Option (Grid 12) := box27929_14_gram7_run64Rows.map Grid.ofRows
private theorem box27929_14_gram7_run64_eq : (box27929_14_gram7_run32.bind (run row27929Orientation.signs 6 0x7651764164a994a6648585a4)) = box27929_14_gram7_run64 := by decide +kernel

private theorem box27929_14_gram7_run : box27929_14_gram5_right.bind (run row27929Orientation.signs 70 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a596648585a4617475b395735073526361327681403186215321947043702130951054a8617475b361735073526376818571547153714371827175314031437032707130) = box27929_14_gram7_run64 :=
  run_from_eq row27929Orientation.signs 32 38 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a596648585a4617475b395735073526361327681403186215321947043702130951054a8617475b361735073526376818571547153714371827175314031437032707130 box27929_14_gram7_run0_eq (run_from_eq row27929Orientation.signs 32 6 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a5966485 box27929_14_gram7_run32_eq (box27929_14_gram7_run64_eq))

def box27929_14_gram7 : Tree 12 := .close 70 0x7651764164a994a6648585a461747164613254718621947076402130321064a994a6a596648585a4617475b39573607354714031862153219470437021309510321064a954a894a6a596648585a4617475b395735073526361327681403186215321947043702130951054a8617475b361735073526376818571547153714371827175314031437032707130
private theorem box27929_14_gram7_checked : box27929_14_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram7_run (by decide +kernel)

def box27929_14_gram5 : Tree 12 := .split 13 0x64a8a59695738621951075b38093617390738073507382717130 0 7 (57919622554664) box27929_14_gram6 box27929_14_gram7
private theorem box27929_14_gram5_checked : box27929_14_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram5_run box27929_14_gram5_left_eq box27929_14_gram5_right_eq box27929_14_gram6_checked box27929_14_gram7_checked

private def box27929_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram4_right.bind (run row27929Orientation.signs 32 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b3957382735273507354714031532121309510321085b743b7a78575b39073507352636132435153219180b470213085b7b387b0879783807352635471753132707130))).map Grid.toRows)
private def box27929_14_gram8_run0 : Option (Grid 12) := box27929_14_gram8_run0Rows.map Grid.ofRows
private theorem box27929_14_gram8_run0_eq : (box27929_14_gram4_right.bind (run row27929Orientation.signs 32 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b3957382735273507354714031532121309510321085b743b7a78575b39073507352636132435153219180b470213085b7b387b0879783807352635471753132707130)) = box27929_14_gram8_run0 := by decide +kernel

private def box27929_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram8_run0.bind (run row27929Orientation.signs 15 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b39573))).map Grid.toRows)
private def box27929_14_gram8_run32 : Option (Grid 12) := box27929_14_gram8_run32Rows.map Grid.ofRows
private theorem box27929_14_gram8_run32_eq : (box27929_14_gram8_run0.bind (run row27929Orientation.signs 15 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b39573)) = box27929_14_gram8_run32 := by decide +kernel

private theorem box27929_14_gram8_run : box27929_14_gram4_right.bind (run row27929Orientation.signs 47 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b3957382735273507354714031532121309510321085b743b7a78575b39073507352636132435153219180b470213085b7b387b0879783807352635471753132707130) = box27929_14_gram8_run32 :=
  run_from_eq row27929Orientation.signs 32 15 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b3957382735273507354714031532121309510321085b743b7a78575b39073507352636132435153219180b470213085b7b387b0879783807352635471753132707130 box27929_14_gram8_run0_eq (box27929_14_gram8_run32_eq)

def box27929_14_gram8 : Tree 12 := .close 47 0xa097a075a084a75475b3a062a28153216021547054a8a596a17475b3957382735273507354714031532121309510321085b743b7a78575b39073507352636132435153219180b470213085b7b387b0879783807352635471753132707130
private theorem box27929_14_gram8_checked : box27929_14_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram8_run (by decide +kernel)

def box27929_14_gram4 : Tree 12 := .split 6 0x213032102130321021303270 3 7 (55747005335960) box27929_14_gram5 box27929_14_gram8
private theorem box27929_14_gram4_checked : box27929_14_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram4_run box27929_14_gram4_left_eq box27929_14_gram4_right_eq box27929_14_gram5_checked box27929_14_gram8_checked

private def box27929_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram3_right.bind (run row27929Orientation.signs 2 0x91757130))).map Grid.toRows)
private def box27929_14_gram9_run0 : Option (Grid 12) := box27929_14_gram9_run0Rows.map Grid.ofRows
private theorem box27929_14_gram9_run0_eq : (box27929_14_gram3_right.bind (run row27929Orientation.signs 2 0x91757130)) = box27929_14_gram9_run0 := by decide +kernel

private theorem box27929_14_gram9_run : box27929_14_gram3_right.bind (run row27929Orientation.signs 2 0x91757130) = box27929_14_gram9_run0 :=
  box27929_14_gram9_run0_eq

private def box27929_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram9_run0 0 0 3 7 (55747005335960) false).map Grid.toRows)
private def box27929_14_gram9_left : Option (Grid 12) := box27929_14_gram9_leftRows.map Grid.ofRows
private theorem box27929_14_gram9_left_eq : splitChild? row27929Orientation.signs box27929_14_gram9_run0 0 0 3 7 (55747005335960) false = box27929_14_gram9_left := by decide +kernel

private def box27929_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram9_run0 0 0 3 7 (55747005335960) true).map Grid.toRows)
private def box27929_14_gram9_right : Option (Grid 12) := box27929_14_gram9_rightRows.map Grid.ofRows
private theorem box27929_14_gram9_right_eq : splitChild? row27929Orientation.signs box27929_14_gram9_run0 0 0 3 7 (55747005335960) true = box27929_14_gram9_right := by decide +kernel

private def box27929_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram9_left.bind (run row27929Orientation.signs 4 0x437575b354717130))).map Grid.toRows)
private def box27929_14_gram10_run0 : Option (Grid 12) := box27929_14_gram10_run0Rows.map Grid.ofRows
private theorem box27929_14_gram10_run0_eq : (box27929_14_gram9_left.bind (run row27929Orientation.signs 4 0x437575b354717130)) = box27929_14_gram10_run0 := by decide +kernel

private theorem box27929_14_gram10_run : box27929_14_gram9_left.bind (run row27929Orientation.signs 4 0x437575b354717130) = box27929_14_gram10_run0 :=
  box27929_14_gram10_run0_eq

private def box27929_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram10_run0 0 0 0 7 (89433682052542) false).map Grid.toRows)
private def box27929_14_gram10_left : Option (Grid 12) := box27929_14_gram10_leftRows.map Grid.ofRows
private theorem box27929_14_gram10_left_eq : splitChild? row27929Orientation.signs box27929_14_gram10_run0 0 0 0 7 (89433682052542) false = box27929_14_gram10_left := by decide +kernel

private def box27929_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram10_run0 0 0 0 7 (89433682052542) true).map Grid.toRows)
private def box27929_14_gram10_right : Option (Grid 12) := box27929_14_gram10_rightRows.map Grid.ofRows
private theorem box27929_14_gram10_right_eq : splitChild? row27929Orientation.signs box27929_14_gram10_run0 0 0 0 7 (89433682052542) true = box27929_14_gram10_right := by decide +kernel

private def box27929_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram10_left.bind (run row27929Orientation.signs 6 0x9510a7859073507385717130))).map Grid.toRows)
private def box27929_14_gram11_run0 : Option (Grid 12) := box27929_14_gram11_run0Rows.map Grid.ofRows
private theorem box27929_14_gram11_run0_eq : (box27929_14_gram10_left.bind (run row27929Orientation.signs 6 0x9510a7859073507385717130)) = box27929_14_gram11_run0 := by decide +kernel

private theorem box27929_14_gram11_run : box27929_14_gram10_left.bind (run row27929Orientation.signs 6 0x9510a7859073507385717130) = box27929_14_gram11_run0 :=
  box27929_14_gram11_run0_eq

private def box27929_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram11_run0 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27929_14_gram11_left : Option (Grid 12) := box27929_14_gram11_leftRows.map Grid.ofRows
private theorem box27929_14_gram11_left_eq : splitChild? row27929Orientation.signs box27929_14_gram11_run0 0 0 3 7 (44750444456426) false = box27929_14_gram11_left := by decide +kernel

private def box27929_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram11_run0 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27929_14_gram11_right : Option (Grid 12) := box27929_14_gram11_rightRows.map Grid.ofRows
private theorem box27929_14_gram11_right_eq : splitChild? row27929Orientation.signs box27929_14_gram11_run0 0 0 3 7 (44750444456426) true = box27929_14_gram11_right := by decide +kernel

private def box27929_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram11_left.bind (run row27929Orientation.signs 30 0x71a5a175a174a754a7935471754154a8a596a37585a4a75475b3a793957385735471951054a8b387a596a38697839083867395739073807350737130))).map Grid.toRows)
private def box27929_14_gram12_run0 : Option (Grid 12) := box27929_14_gram12_run0Rows.map Grid.ofRows
private theorem box27929_14_gram12_run0_eq : (box27929_14_gram11_left.bind (run row27929Orientation.signs 30 0x71a5a175a174a754a7935471754154a8a596a37585a4a75475b3a793957385735471951054a8b387a596a38697839083867395739073807350737130)) = box27929_14_gram12_run0 := by decide +kernel

private theorem box27929_14_gram12_run : box27929_14_gram11_left.bind (run row27929Orientation.signs 30 0x71a5a175a174a754a7935471754154a8a596a37585a4a75475b3a793957385735471951054a8b387a596a38697839083867395739073807350737130) = box27929_14_gram12_run0 :=
  box27929_14_gram12_run0_eq

def box27929_14_gram12 : Tree 12 := .close 30 0x71a5a175a174a754a7935471754154a8a596a37585a4a75475b3a793957385735471951054a8b387a596a38697839083867395739073807350737130
private theorem box27929_14_gram12_checked : box27929_14_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram12_run (by decide +kernel)

private def box27929_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram11_right.bind (run row27929Orientation.signs 32 0xa07575a4a794a094a754547194a0a7909470a596a075a084a75475b3a793a062a2815471537140312130951054a8a098b387a596a386a17475b39783908386739573827380736073507376328571537143717531437032707130))).map Grid.toRows)
private def box27929_14_gram13_run0 : Option (Grid 12) := box27929_14_gram13_run0Rows.map Grid.ofRows
private theorem box27929_14_gram13_run0_eq : (box27929_14_gram11_right.bind (run row27929Orientation.signs 32 0xa07575a4a794a094a754547194a0a7909470a596a075a084a75475b3a793a062a2815471537140312130951054a8a098b387a596a386a17475b39783908386739573827380736073507376328571537143717531437032707130)) = box27929_14_gram13_run0 := by decide +kernel

private def box27929_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram13_run0.bind (run row27929Orientation.signs 13 0xa07575a4a794a094a754547194a0a7909470a596a075a084a754))).map Grid.toRows)
private def box27929_14_gram13_run32 : Option (Grid 12) := box27929_14_gram13_run32Rows.map Grid.ofRows
private theorem box27929_14_gram13_run32_eq : (box27929_14_gram13_run0.bind (run row27929Orientation.signs 13 0xa07575a4a794a094a754547194a0a7909470a596a075a084a754)) = box27929_14_gram13_run32 := by decide +kernel

private theorem box27929_14_gram13_run : box27929_14_gram11_right.bind (run row27929Orientation.signs 45 0xa07575a4a794a094a754547194a0a7909470a596a075a084a75475b3a793a062a2815471537140312130951054a8a098b387a596a386a17475b39783908386739573827380736073507376328571537143717531437032707130) = box27929_14_gram13_run32 :=
  run_from_eq row27929Orientation.signs 32 13 0xa07575a4a794a094a754547194a0a7909470a596a075a084a75475b3a793a062a2815471537140312130951054a8a098b387a596a386a17475b39783908386739573827380736073507376328571537143717531437032707130 box27929_14_gram13_run0_eq (box27929_14_gram13_run32_eq)

def box27929_14_gram13 : Tree 12 := .close 45 0xa07575a4a794a094a754547194a0a7909470a596a075a084a75475b3a793a062a2815471537140312130951054a8a098b387a596a386a17475b39783908386739573827380736073507376328571537143717531437032707130
private theorem box27929_14_gram13_checked : box27929_14_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram13_run (by decide +kernel)

def box27929_14_gram11 : Tree 12 := .split 6 0x9510a7859073507385717130 3 7 (44750444456426) box27929_14_gram12 box27929_14_gram13
private theorem box27929_14_gram11_checked : box27929_14_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram11_run box27929_14_gram11_left_eq box27929_14_gram11_right_eq box27929_14_gram12_checked box27929_14_gram13_checked

private def box27929_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram10_right.bind (run row27929Orientation.signs 1 0x4370))).map Grid.toRows)
private def box27929_14_gram14_run0 : Option (Grid 12) := box27929_14_gram14_run0Rows.map Grid.ofRows
private theorem box27929_14_gram14_run0_eq : (box27929_14_gram10_right.bind (run row27929Orientation.signs 1 0x4370)) = box27929_14_gram14_run0 := by decide +kernel

private theorem box27929_14_gram14_run : box27929_14_gram10_right.bind (run row27929Orientation.signs 1 0x4370) = box27929_14_gram14_run0 :=
  box27929_14_gram14_run0_eq

private def box27929_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram14_run0 0 0 3 7 (44750444456426) false).map Grid.toRows)
private def box27929_14_gram14_left : Option (Grid 12) := box27929_14_gram14_leftRows.map Grid.ofRows
private theorem box27929_14_gram14_left_eq : splitChild? row27929Orientation.signs box27929_14_gram14_run0 0 0 3 7 (44750444456426) false = box27929_14_gram14_left := by decide +kernel

private def box27929_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram14_run0 0 0 3 7 (44750444456426) true).map Grid.toRows)
private def box27929_14_gram14_right : Option (Grid 12) := box27929_14_gram14_rightRows.map Grid.ofRows
private theorem box27929_14_gram14_right_eq : splitChild? row27929Orientation.signs box27929_14_gram14_run0 0 0 3 7 (44750444456426) true = box27929_14_gram14_right := by decide +kernel

private def box27929_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram14_left.bind (run row27929Orientation.signs 20 0x54a8a596951095738573507375b3b0734031b387b087a386a7939783908386739073807343717130))).map Grid.toRows)
private def box27929_14_gram15_run0 : Option (Grid 12) := box27929_14_gram15_run0Rows.map Grid.ofRows
private theorem box27929_14_gram15_run0_eq : (box27929_14_gram14_left.bind (run row27929Orientation.signs 20 0x54a8a596951095738573507375b3b0734031b387b087a386a7939783908386739073807343717130)) = box27929_14_gram15_run0 := by decide +kernel

private theorem box27929_14_gram15_run : box27929_14_gram14_left.bind (run row27929Orientation.signs 20 0x54a8a596951095738573507375b3b0734031b387b087a386a7939783908386739073807343717130) = box27929_14_gram15_run0 :=
  box27929_14_gram15_run0_eq

private def box27929_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram15_run0 0 0 0 7 (97312196927011) false).map Grid.toRows)
private def box27929_14_gram15_left : Option (Grid 12) := box27929_14_gram15_leftRows.map Grid.ofRows
private theorem box27929_14_gram15_left_eq : splitChild? row27929Orientation.signs box27929_14_gram15_run0 0 0 0 7 (97312196927011) false = box27929_14_gram15_left := by decide +kernel

private def box27929_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram15_run0 0 0 0 7 (97312196927011) true).map Grid.toRows)
private def box27929_14_gram15_right : Option (Grid 12) := box27929_14_gram15_rightRows.map Grid.ofRows
private theorem box27929_14_gram15_right_eq : splitChild? row27929Orientation.signs box27929_14_gram15_run0 0 0 0 7 (97312196927011) true = box27929_14_gram15_right := by decide +kernel

private def box27929_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram15_left.bind (run row27929Orientation.signs 8 0x71a5a174a754a793a354547143717130))).map Grid.toRows)
private def box27929_14_gram16_run0 : Option (Grid 12) := box27929_14_gram16_run0Rows.map Grid.ofRows
private theorem box27929_14_gram16_run0_eq : (box27929_14_gram15_left.bind (run row27929Orientation.signs 8 0x71a5a174a754a793a354547143717130)) = box27929_14_gram16_run0 := by decide +kernel

private theorem box27929_14_gram16_run : box27929_14_gram15_left.bind (run row27929Orientation.signs 8 0x71a5a174a754a793a354547143717130) = box27929_14_gram16_run0 :=
  box27929_14_gram16_run0_eq

def box27929_14_gram16 : Tree 12 := .close 8 0x71a5a174a754a793a354547143717130
private theorem box27929_14_gram16_checked : box27929_14_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram16_run (by decide +kernel)

private def box27929_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram15_right.bind (run row27929Orientation.signs 32 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7a596a19661b585a4a1746174a754a793b1326471b4702130951064a854a884b7b08761b5a37585a4a7549083b673b273b1739173807376325471b47032707130))).map Grid.toRows)
private def box27929_14_gram17_run0 : Option (Grid 12) := box27929_14_gram17_run0Rows.map Grid.ofRows
private theorem box27929_14_gram17_run0_eq : (box27929_14_gram15_right.bind (run row27929Orientation.signs 32 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7a596a19661b585a4a1746174a754a793b1326471b4702130951064a854a884b7b08761b5a37585a4a7549083b673b273b1739173807376325471b47032707130)) = box27929_14_gram17_run0 := by decide +kernel

private def box27929_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram17_run0.bind (run row27929Orientation.signs 13 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7))).map Grid.toRows)
private def box27929_14_gram17_run32 : Option (Grid 12) := box27929_14_gram17_run32Rows.map Grid.ofRows
private theorem box27929_14_gram17_run32_eq : (box27929_14_gram17_run0.bind (run row27929Orientation.signs 13 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7)) = box27929_14_gram17_run32 := by decide +kernel

private theorem box27929_14_gram17_run : box27929_14_gram15_right.bind (run row27929Orientation.signs 45 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7a596a19661b585a4a1746174a754a793b1326471b4702130951064a854a884b7b08761b5a37585a4a7549083b673b273b1739173807376325471b47032707130) = box27929_14_gram17_run32 :=
  run_from_eq row27929Orientation.signs 32 13 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7a596a19661b585a4a1746174a754a793b1326471b4702130951064a854a884b7b08761b5a37585a4a7549083b673b273b1739173807376325471b47032707130 box27929_14_gram17_run0_eq (box27929_14_gram17_run32_eq)

def box27929_14_gram17 : Tree 12 := .close 45 0x91a7a19771a5a175a174a75475a154717561a75161a954a884b7a596a19661b585a4a1746174a754a793b1326471b4702130951064a854a884b7b08761b5a37585a4a7549083b673b273b1739173807376325471b47032707130
private theorem box27929_14_gram17_checked : box27929_14_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram17_run (by decide +kernel)

def box27929_14_gram15 : Tree 12 := .split 20 0x54a8a596951095738573507375b3b0734031b387b087a386a7939783908386739073807343717130 0 7 (97312196927011) box27929_14_gram16 box27929_14_gram17
private theorem box27929_14_gram15_checked : box27929_14_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram15_run box27929_14_gram15_left_eq box27929_14_gram15_right_eq box27929_14_gram16_checked box27929_14_gram17_checked

private def box27929_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram14_right.bind (run row27929Orientation.signs 24 0x71a5a174a793a596a375a7549573547154a8a59675b3a793957385739510b387a38675b3978390838673807350737130))).map Grid.toRows)
private def box27929_14_gram18_run0 : Option (Grid 12) := box27929_14_gram18_run0Rows.map Grid.ofRows
private theorem box27929_14_gram18_run0_eq : (box27929_14_gram14_right.bind (run row27929Orientation.signs 24 0x71a5a174a793a596a375a7549573547154a8a59675b3a793957385739510b387a38675b3978390838673807350737130)) = box27929_14_gram18_run0 := by decide +kernel

private theorem box27929_14_gram18_run : box27929_14_gram14_right.bind (run row27929Orientation.signs 24 0x71a5a174a793a596a375a7549573547154a8a59675b3a793957385739510b387a38675b3978390838673807350737130) = box27929_14_gram18_run0 :=
  box27929_14_gram18_run0_eq

def box27929_14_gram18 : Tree 12 := .close 24 0x71a5a174a793a596a375a7549573547154a8a59675b3a793957385739510b387a38675b3978390838673807350737130
private theorem box27929_14_gram18_checked : box27929_14_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram18_run (by decide +kernel)

def box27929_14_gram14 : Tree 12 := .split 1 0x4370 3 7 (44750444456426) box27929_14_gram15 box27929_14_gram18
private theorem box27929_14_gram14_checked : box27929_14_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram14_run box27929_14_gram14_left_eq box27929_14_gram14_right_eq box27929_14_gram15_checked box27929_14_gram18_checked

def box27929_14_gram10 : Tree 12 := .split 4 0x437575b354717130 0 7 (89433682052542) box27929_14_gram11 box27929_14_gram14
private theorem box27929_14_gram10_checked : box27929_14_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram10_run box27929_14_gram10_left_eq box27929_14_gram10_right_eq box27929_14_gram11_checked box27929_14_gram14_checked

private def box27929_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram9_right.bind (run row27929Orientation.signs 3 0x75b3b3879783))).map Grid.toRows)
private def box27929_14_gram19_run0 : Option (Grid 12) := box27929_14_gram19_run0Rows.map Grid.ofRows
private theorem box27929_14_gram19_run0_eq : (box27929_14_gram9_right.bind (run row27929Orientation.signs 3 0x75b3b3879783)) = box27929_14_gram19_run0 := by decide +kernel

private theorem box27929_14_gram19_run : box27929_14_gram9_right.bind (run row27929Orientation.signs 3 0x75b3b3879783) = box27929_14_gram19_run0 :=
  box27929_14_gram19_run0_eq

private def box27929_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram19_run0 0 0 0 7 (89433682052542) false).map Grid.toRows)
private def box27929_14_gram19_left : Option (Grid 12) := box27929_14_gram19_leftRows.map Grid.ofRows
private theorem box27929_14_gram19_left_eq : splitChild? row27929Orientation.signs box27929_14_gram19_run0 0 0 0 7 (89433682052542) false = box27929_14_gram19_left := by decide +kernel

private def box27929_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram19_run0 0 0 0 7 (89433682052542) true).map Grid.toRows)
private def box27929_14_gram19_right : Option (Grid 12) := box27929_14_gram19_rightRows.map Grid.ofRows
private theorem box27929_14_gram19_right_eq : splitChild? row27929Orientation.signs box27929_14_gram19_run0 0 0 0 7 (89433682052542) true = box27929_14_gram19_right := by decide +kernel

private def box27929_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram19_left.bind (run row27929Orientation.signs 32 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b34351a0414031951054a843b7a596a386a174957350735471537143518621b47021309510b087a78575b391736173907380735073857154715371827132707130))).map Grid.toRows)
private def box27929_14_gram20_run0 : Option (Grid 12) := box27929_14_gram20_run0Rows.map Grid.ofRows
private theorem box27929_14_gram20_run0_eq : (box27929_14_gram19_left.bind (run row27929Orientation.signs 32 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b34351a0414031951054a843b7a596a386a174957350735471537143518621b47021309510b087a78575b391736173907380735073857154715371827132707130)) = box27929_14_gram20_run0 := by decide +kernel

private def box27929_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram20_run0.bind (run row27929Orientation.signs 16 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b3))).map Grid.toRows)
private def box27929_14_gram20_run32 : Option (Grid 12) := box27929_14_gram20_run32Rows.map Grid.ofRows
private theorem box27929_14_gram20_run32_eq : (box27929_14_gram20_run0.bind (run row27929Orientation.signs 16 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b3)) = box27929_14_gram20_run32 := by decide +kernel

private theorem box27929_14_gram20_run : box27929_14_gram19_left.bind (run row27929Orientation.signs 48 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b34351a0414031951054a843b7a596a386a174957350735471537143518621b47021309510b087a78575b391736173907380735073857154715371827132707130) = box27929_14_gram20_run32 :=
  run_from_eq row27929Orientation.signs 32 16 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b34351a0414031951054a843b7a596a386a174957350735471537143518621b47021309510b087a78575b391736173907380735073857154715371827132707130 box27929_14_gram20_run0_eq (box27929_14_gram20_run32_eq)

def box27929_14_gram20 : Tree 12 := .close 48 0x71a5a175a174a754a751a740a596a175a174a793a0839573a0815471a35475b34351a0414031951054a843b7a596a386a174957350735471537143518621b47021309510b087a78575b391736173907380735073857154715371827132707130
private theorem box27929_14_gram20_checked : box27929_14_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram20_run (by decide +kernel)

private def box27929_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram19_right.bind (run row27929Orientation.signs 1 0x7681))).map Grid.toRows)
private def box27929_14_gram21_run0 : Option (Grid 12) := box27929_14_gram21_run0Rows.map Grid.ofRows
private theorem box27929_14_gram21_run0_eq : (box27929_14_gram19_right.bind (run row27929Orientation.signs 1 0x7681)) = box27929_14_gram21_run0 := by decide +kernel

private theorem box27929_14_gram21_run : box27929_14_gram19_right.bind (run row27929Orientation.signs 1 0x7681) = box27929_14_gram21_run0 :=
  box27929_14_gram21_run0_eq

private def box27929_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram21_run0 0 0 3 7 (66743566215494) false).map Grid.toRows)
private def box27929_14_gram21_left : Option (Grid 12) := box27929_14_gram21_leftRows.map Grid.ofRows
private theorem box27929_14_gram21_left_eq : splitChild? row27929Orientation.signs box27929_14_gram21_run0 0 0 3 7 (66743566215494) false = box27929_14_gram21_left := by decide +kernel

private def box27929_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram21_run0 0 0 3 7 (66743566215494) true).map Grid.toRows)
private def box27929_14_gram21_right : Option (Grid 12) := box27929_14_gram21_rightRows.map Grid.ofRows
private theorem box27929_14_gram21_right_eq : splitChild? row27929Orientation.signs box27929_14_gram21_run0 0 0 3 7 (66743566215494) true = box27929_14_gram21_right := by decide +kernel

private def box27929_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram21_left.bind (run row27929Orientation.signs 24 0xa17575a4a174a7545471a75154a8a596a175a17475b3957385715371b387a796a59675b3978395737632537132707130))).map Grid.toRows)
private def box27929_14_gram22_run0 : Option (Grid 12) := box27929_14_gram22_run0Rows.map Grid.ofRows
private theorem box27929_14_gram22_run0_eq : (box27929_14_gram21_left.bind (run row27929Orientation.signs 24 0xa17575a4a174a7545471a75154a8a596a175a17475b3957385715371b387a796a59675b3978395737632537132707130)) = box27929_14_gram22_run0 := by decide +kernel

private theorem box27929_14_gram22_run : box27929_14_gram21_left.bind (run row27929Orientation.signs 24 0xa17575a4a174a7545471a75154a8a596a175a17475b3957385715371b387a796a59675b3978395737632537132707130) = box27929_14_gram22_run0 :=
  box27929_14_gram22_run0_eq

def box27929_14_gram22 : Tree 12 := .close 24 0xa17575a4a174a7545471a75154a8a596a175a17475b3957385715371b387a796a59675b3978395737632537132707130
private theorem box27929_14_gram22_checked : box27929_14_gram22.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram22_run (by decide +kernel)

private def box27929_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram21_right.bind (run row27929Orientation.signs 24 0xa7545471a75154a8a5969576a175a17475b395738573763253713297b387a796a59675b3978395737632537132707130))).map Grid.toRows)
private def box27929_14_gram23_run0 : Option (Grid 12) := box27929_14_gram23_run0Rows.map Grid.ofRows
private theorem box27929_14_gram23_run0_eq : (box27929_14_gram21_right.bind (run row27929Orientation.signs 24 0xa7545471a75154a8a5969576a175a17475b395738573763253713297b387a796a59675b3978395737632537132707130)) = box27929_14_gram23_run0 := by decide +kernel

private theorem box27929_14_gram23_run : box27929_14_gram21_right.bind (run row27929Orientation.signs 24 0xa7545471a75154a8a5969576a175a17475b395738573763253713297b387a796a59675b3978395737632537132707130) = box27929_14_gram23_run0 :=
  box27929_14_gram23_run0_eq

def box27929_14_gram23 : Tree 12 := .close 24 0xa7545471a75154a8a5969576a175a17475b395738573763253713297b387a796a59675b3978395737632537132707130
private theorem box27929_14_gram23_checked : box27929_14_gram23.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram23_run (by decide +kernel)

def box27929_14_gram21 : Tree 12 := .split 1 0x7681 3 7 (66743566215494) box27929_14_gram22 box27929_14_gram23
private theorem box27929_14_gram21_checked : box27929_14_gram21.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram21_run box27929_14_gram21_left_eq box27929_14_gram21_right_eq box27929_14_gram22_checked box27929_14_gram23_checked

def box27929_14_gram19 : Tree 12 := .split 3 0x75b3b3879783 0 7 (89433682052542) box27929_14_gram20 box27929_14_gram21
private theorem box27929_14_gram19_checked : box27929_14_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram19_run box27929_14_gram19_left_eq box27929_14_gram19_right_eq box27929_14_gram20_checked box27929_14_gram21_checked

def box27929_14_gram9 : Tree 12 := .split 2 0x91757130 3 7 (55747005335960) box27929_14_gram10 box27929_14_gram19
private theorem box27929_14_gram9_checked : box27929_14_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram9_run box27929_14_gram9_left_eq box27929_14_gram9_right_eq box27929_14_gram10_checked box27929_14_gram19_checked

def box27929_14_gram3 : Tree 12 := .split 1 0x75b3 0 7 (73676652303603) box27929_14_gram4 box27929_14_gram9
private theorem box27929_14_gram3_checked : box27929_14_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram3_run box27929_14_gram3_left_eq box27929_14_gram3_right_eq box27929_14_gram4_checked box27929_14_gram9_checked

private def box27929_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram2_right.bind (run row27929Orientation.signs 10 0x3210213032102130321021303210213076533270))).map Grid.toRows)
private def box27929_14_gram24_run0 : Option (Grid 12) := box27929_14_gram24_run0Rows.map Grid.ofRows
private theorem box27929_14_gram24_run0_eq : (box27929_14_gram2_right.bind (run row27929Orientation.signs 10 0x3210213032102130321021303210213076533270)) = box27929_14_gram24_run0 := by decide +kernel

private theorem box27929_14_gram24_run : box27929_14_gram2_right.bind (run row27929Orientation.signs 10 0x3210213032102130321021303210213076533270) = box27929_14_gram24_run0 :=
  box27929_14_gram24_run0_eq

private def box27929_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram24_run0 0 0 0 7 (73676652303603) false).map Grid.toRows)
private def box27929_14_gram24_left : Option (Grid 12) := box27929_14_gram24_leftRows.map Grid.ofRows
private theorem box27929_14_gram24_left_eq : splitChild? row27929Orientation.signs box27929_14_gram24_run0 0 0 0 7 (73676652303603) false = box27929_14_gram24_left := by decide +kernel

private def box27929_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram24_run0 0 0 0 7 (73676652303603) true).map Grid.toRows)
private def box27929_14_gram24_right : Option (Grid 12) := box27929_14_gram24_rightRows.map Grid.ofRows
private theorem box27929_14_gram24_right_eq : splitChild? row27929Orientation.signs box27929_14_gram24_run0 0 0 0 7 (73676652303603) true = box27929_14_gram24_right := by decide +kernel

private def box27929_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram24_left.bind (run row27929Orientation.signs 17 0x7350753053b7b38773b575b3507375325231532132702130b3875263703232707320))).map Grid.toRows)
private def box27929_14_gram25_run0 : Option (Grid 12) := box27929_14_gram25_run0Rows.map Grid.ofRows
private theorem box27929_14_gram25_run0_eq : (box27929_14_gram24_left.bind (run row27929Orientation.signs 17 0x7350753053b7b38773b575b3507375325231532132702130b3875263703232707320)) = box27929_14_gram25_run0 := by decide +kernel

private theorem box27929_14_gram25_run : box27929_14_gram24_left.bind (run row27929Orientation.signs 17 0x7350753053b7b38773b575b3507375325231532132702130b3875263703232707320) = box27929_14_gram25_run0 :=
  box27929_14_gram25_run0_eq

def box27929_14_gram25 : Tree 12 := .close 17 0x7350753053b7b38773b575b3507375325231532132702130b3875263703232707320
private theorem box27929_14_gram25_checked : box27929_14_gram25.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram25_run (by decide +kernel)

private theorem box27929_14_gram26_run : box27929_14_gram24_right.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram24_right :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram24_right

private def box27929_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram24_right 0 0 3 7 (99733248854096) false).map Grid.toRows)
private def box27929_14_gram26_left : Option (Grid 12) := box27929_14_gram26_leftRows.map Grid.ofRows
private theorem box27929_14_gram26_left_eq : splitChild? row27929Orientation.signs box27929_14_gram24_right 0 0 3 7 (99733248854096) false = box27929_14_gram26_left := by decide +kernel

private def box27929_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram24_right 0 0 3 7 (99733248854096) true).map Grid.toRows)
private def box27929_14_gram26_right : Option (Grid 12) := box27929_14_gram26_rightRows.map Grid.ofRows
private theorem box27929_14_gram26_right_eq : splitChild? row27929Orientation.signs box27929_14_gram24_right 0 0 3 7 (99733248854096) true = box27929_14_gram26_right := by decide +kernel

private def box27929_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram26_left.bind (run row27929Orientation.signs 9 0x2130a18475b38273543143b73297b3879783))).map Grid.toRows)
private def box27929_14_gram27_run0 : Option (Grid 12) := box27929_14_gram27_run0Rows.map Grid.ofRows
private theorem box27929_14_gram27_run0_eq : (box27929_14_gram26_left.bind (run row27929Orientation.signs 9 0x2130a18475b38273543143b73297b3879783)) = box27929_14_gram27_run0 := by decide +kernel

private theorem box27929_14_gram27_run : box27929_14_gram26_left.bind (run row27929Orientation.signs 9 0x2130a18475b38273543143b73297b3879783) = box27929_14_gram27_run0 :=
  box27929_14_gram27_run0_eq

private def box27929_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram27_run0 0 0 0 7 (89433682052542) false).map Grid.toRows)
private def box27929_14_gram27_left : Option (Grid 12) := box27929_14_gram27_leftRows.map Grid.ofRows
private theorem box27929_14_gram27_left_eq : splitChild? row27929Orientation.signs box27929_14_gram27_run0 0 0 0 7 (89433682052542) false = box27929_14_gram27_left := by decide +kernel

private def box27929_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram27_run0 0 0 0 7 (89433682052542) true).map Grid.toRows)
private def box27929_14_gram27_right : Option (Grid 12) := box27929_14_gram27_rightRows.map Grid.ofRows
private theorem box27929_14_gram27_right_eq : splitChild? row27929Orientation.signs box27929_14_gram27_run0 0 0 0 7 (89433682052542) true = box27929_14_gram27_right := by decide +kernel

private def box27929_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram27_left.bind (run row27929Orientation.signs 25 0x7083805353718051503153707130851085b775b38193537173517531503191805370917575b3807350735371753195707130))).map Grid.toRows)
private def box27929_14_gram28_run0 : Option (Grid 12) := box27929_14_gram28_run0Rows.map Grid.ofRows
private theorem box27929_14_gram28_run0_eq : (box27929_14_gram27_left.bind (run row27929Orientation.signs 25 0x7083805353718051503153707130851085b775b38193537173517531503191805370917575b3807350735371753195707130)) = box27929_14_gram28_run0 := by decide +kernel

private theorem box27929_14_gram28_run : box27929_14_gram27_left.bind (run row27929Orientation.signs 25 0x7083805353718051503153707130851085b775b38193537173517531503191805370917575b3807350735371753195707130) = box27929_14_gram28_run0 :=
  box27929_14_gram28_run0_eq

def box27929_14_gram28 : Tree 12 := .close 25 0x7083805353718051503153707130851085b775b38193537173517531503191805370917575b3807350735371753195707130
private theorem box27929_14_gram28_checked : box27929_14_gram28.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram28_run (by decide +kernel)

private def box27929_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram27_right.bind (run row27929Orientation.signs 32 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a79095105073a162a0815471537191756175a17475b39573a162a062609776219510a796a29661755073609253717621918092702130617390738073a28132707130))).map Grid.toRows)
private def box27929_14_gram29_run0 : Option (Grid 12) := box27929_14_gram29_run0Rows.map Grid.ofRows
private theorem box27929_14_gram29_run0_eq : (box27929_14_gram27_right.bind (run row27929Orientation.signs 32 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a79095105073a162a0815471537191756175a17475b39573a162a062609776219510a796a29661755073609253717621918092702130617390738073a28132707130)) = box27929_14_gram29_run0 := by decide +kernel

private def box27929_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram29_run0.bind (run row27929Orientation.signs 25 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a790))).map Grid.toRows)
private def box27929_14_gram29_run32 : Option (Grid 12) := box27929_14_gram29_run32Rows.map Grid.ofRows
private theorem box27929_14_gram29_run32_eq : (box27929_14_gram29_run0.bind (run row27929Orientation.signs 25 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a790)) = box27929_14_gram29_run32 := by decide +kernel

private theorem box27929_14_gram29_run : box27929_14_gram27_right.bind (run row27929Orientation.signs 57 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a79095105073a162a0815471537191756175a17475b39573a162a062609776219510a796a29661755073609253717621918092702130617390738073a28132707130) = box27929_14_gram29_run32 :=
  run_from_eq row27929Orientation.signs 32 25 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a79095105073a162a0815471537191756175a17475b39573a162a062609776219510a796a29661755073609253717621918092702130617390738073a28132707130 box27929_14_gram29_run0_eq (box27929_14_gram29_run32_eq)

private def box27929_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram29_run32 0 0 3 7 (88736687974562) false).map Grid.toRows)
private def box27929_14_gram29_left : Option (Grid 12) := box27929_14_gram29_leftRows.map Grid.ofRows
private theorem box27929_14_gram29_left_eq : splitChild? row27929Orientation.signs box27929_14_gram29_run32 0 0 3 7 (88736687974562) false = box27929_14_gram29_left := by decide +kernel

private def box27929_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram29_run32 0 0 3 7 (88736687974562) true).map Grid.toRows)
private def box27929_14_gram29_right : Option (Grid 12) := box27929_14_gram29_rightRows.map Grid.ofRows
private theorem box27929_14_gram29_right_eq : splitChild? row27929Orientation.signs box27929_14_gram29_run32 0 0 3 7 (88736687974562) true = box27929_14_gram29_right := by decide +kernel

private def box27929_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram29_left.bind (run row27929Orientation.signs 9 0xa097a075a75475b3978354715371a7407130))).map Grid.toRows)
private def box27929_14_gram30_run0 : Option (Grid 12) := box27929_14_gram30_run0Rows.map Grid.ofRows
private theorem box27929_14_gram30_run0_eq : (box27929_14_gram29_left.bind (run row27929Orientation.signs 9 0xa097a075a75475b3978354715371a7407130)) = box27929_14_gram30_run0 := by decide +kernel

private theorem box27929_14_gram30_run : box27929_14_gram29_left.bind (run row27929Orientation.signs 9 0xa097a075a75475b3978354715371a7407130) = box27929_14_gram30_run0 :=
  box27929_14_gram30_run0_eq

def box27929_14_gram30 : Tree 12 := .close 9 0xa097a075a75475b3978354715371a7407130
private theorem box27929_14_gram30_checked : box27929_14_gram30.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram30_run (by decide +kernel)

private def box27929_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram29_right.bind (run row27929Orientation.signs 26 0xa265a57452b3b273547153715231a79021303297b387a5969576a075a75475b3978395739073a0815471537175317621a7407130))).map Grid.toRows)
private def box27929_14_gram31_run0 : Option (Grid 12) := box27929_14_gram31_run0Rows.map Grid.ofRows
private theorem box27929_14_gram31_run0_eq : (box27929_14_gram29_right.bind (run row27929Orientation.signs 26 0xa265a57452b3b273547153715231a79021303297b387a5969576a075a75475b3978395739073a0815471537175317621a7407130)) = box27929_14_gram31_run0 := by decide +kernel

private theorem box27929_14_gram31_run : box27929_14_gram29_right.bind (run row27929Orientation.signs 26 0xa265a57452b3b273547153715231a79021303297b387a5969576a075a75475b3978395739073a0815471537175317621a7407130) = box27929_14_gram31_run0 :=
  box27929_14_gram31_run0_eq

def box27929_14_gram31 : Tree 12 := .close 26 0xa265a57452b3b273547153715231a79021303297b387a5969576a075a75475b3978395739073a0815471537175317621a7407130
private theorem box27929_14_gram31_checked : box27929_14_gram31.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram31_run (by decide +kernel)

def box27929_14_gram29 : Tree 12 := .split 57 0xa174a062a79060a9a062a0814031a1748193a162a79060a9a5969175617575b39573a08153714351a17475b381937621a79095105073a162a0815471537191756175a17475b39573a162a062609776219510a796a29661755073609253717621918092702130617390738073a28132707130 3 7 (88736687974562) box27929_14_gram30 box27929_14_gram31
private theorem box27929_14_gram29_checked : box27929_14_gram29.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram29_run box27929_14_gram29_left_eq box27929_14_gram29_right_eq box27929_14_gram30_checked box27929_14_gram31_checked

def box27929_14_gram27 : Tree 12 := .split 9 0x2130a18475b38273543143b73297b3879783 0 7 (89433682052542) box27929_14_gram28 box27929_14_gram29
private theorem box27929_14_gram27_checked : box27929_14_gram27.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram27_run box27929_14_gram27_left_eq box27929_14_gram27_right_eq box27929_14_gram28_checked box27929_14_gram29_checked

private def box27929_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram26_right.bind (run row27929Orientation.signs 32 0x21303210a296617575b352b38193b273927350737163762153212130321075b352b3b27391626132a281532121303210a18452b3b27354319180213043b73297b3879783827380737130))).map Grid.toRows)
private def box27929_14_gram32_run0 : Option (Grid 12) := box27929_14_gram32_run0Rows.map Grid.ofRows
private theorem box27929_14_gram32_run0_eq : (box27929_14_gram26_right.bind (run row27929Orientation.signs 32 0x21303210a296617575b352b38193b273927350737163762153212130321075b352b3b27391626132a281532121303210a18452b3b27354319180213043b73297b3879783827380737130)) = box27929_14_gram32_run0 := by decide +kernel

private def box27929_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram32_run0.bind (run row27929Orientation.signs 5 0x21303210a296617575b3))).map Grid.toRows)
private def box27929_14_gram32_run32 : Option (Grid 12) := box27929_14_gram32_run32Rows.map Grid.ofRows
private theorem box27929_14_gram32_run32_eq : (box27929_14_gram32_run0.bind (run row27929Orientation.signs 5 0x21303210a296617575b3)) = box27929_14_gram32_run32 := by decide +kernel

private theorem box27929_14_gram32_run : box27929_14_gram26_right.bind (run row27929Orientation.signs 37 0x21303210a296617575b352b38193b273927350737163762153212130321075b352b3b27391626132a281532121303210a18452b3b27354319180213043b73297b3879783827380737130) = box27929_14_gram32_run32 :=
  run_from_eq row27929Orientation.signs 32 5 0x21303210a296617575b352b38193b273927350737163762153212130321075b352b3b27391626132a281532121303210a18452b3b27354319180213043b73297b3879783827380737130 box27929_14_gram32_run0_eq (box27929_14_gram32_run32_eq)

private def box27929_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram32_run32 0 0 0 7 (89433682052542) false).map Grid.toRows)
private def box27929_14_gram32_left : Option (Grid 12) := box27929_14_gram32_leftRows.map Grid.ofRows
private theorem box27929_14_gram32_left_eq : splitChild? row27929Orientation.signs box27929_14_gram32_run32 0 0 0 7 (89433682052542) false = box27929_14_gram32_left := by decide +kernel

private def box27929_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram32_run32 0 0 0 7 (89433682052542) true).map Grid.toRows)
private def box27929_14_gram32_right : Option (Grid 12) := box27929_14_gram32_rightRows.map Grid.ofRows
private theorem box27929_14_gram32_right_eq : splitChild? row27929Orientation.signs box27929_14_gram32_run32 0 0 0 7 (89433682052542) true = box27929_14_gram32_right := by decide +kernel

private def box27929_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram32_left.bind (run row27929Orientation.signs 11 0x70525071705175315231503153703270713073207510))).map Grid.toRows)
private def box27929_14_gram33_run0 : Option (Grid 12) := box27929_14_gram33_run0Rows.map Grid.ofRows
private theorem box27929_14_gram33_run0_eq : (box27929_14_gram32_left.bind (run row27929Orientation.signs 11 0x70525071705175315231503153703270713073207510)) = box27929_14_gram33_run0 := by decide +kernel

private theorem box27929_14_gram33_run : box27929_14_gram32_left.bind (run row27929Orientation.signs 11 0x70525071705175315231503153703270713073207510) = box27929_14_gram33_run0 :=
  box27929_14_gram33_run0_eq

def box27929_14_gram33 : Tree 12 := .close 11 0x70525071705175315231503153703270713073207510
private theorem box27929_14_gram33_checked : box27929_14_gram33.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram33_run (by decide +kernel)

private def box27929_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram32_right.bind (run row27929Orientation.signs 32 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a596957661756075a17475b352b3a062a0814051762153219570b47021306097b087a7966175607575b352b3b273907380736073a162a062547150717621532132707130))).map Grid.toRows)
private def box27929_14_gram34_run0 : Option (Grid 12) := box27929_14_gram34_run0Rows.map Grid.ofRows
private theorem box27929_14_gram34_run0_eq : (box27929_14_gram32_right.bind (run row27929Orientation.signs 32 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a596957661756075a17475b352b3a062a0814051762153219570b47021306097b087a7966175607575b352b3b273907380736073a162a062547150717621532132707130)) = box27929_14_gram34_run0 := by decide +kernel

private def box27929_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram34_run0.bind (run row27929Orientation.signs 32 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a5969576))).map Grid.toRows)
private def box27929_14_gram34_run32 : Option (Grid 12) := box27929_14_gram34_run32Rows.map Grid.ofRows
private theorem box27929_14_gram34_run32_eq : (box27929_14_gram34_run0.bind (run row27929Orientation.signs 32 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a5969576)) = box27929_14_gram34_run32 := by decide +kernel

private def box27929_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram34_run32.bind (run row27929Orientation.signs 2 0x431040a9))).map Grid.toRows)
private def box27929_14_gram34_run64 : Option (Grid 12) := box27929_14_gram34_run64Rows.map Grid.ofRows
private theorem box27929_14_gram34_run64_eq : (box27929_14_gram34_run32.bind (run row27929Orientation.signs 2 0x431040a9)) = box27929_14_gram34_run64 := by decide +kernel

private theorem box27929_14_gram34_run : box27929_14_gram32_right.bind (run row27929Orientation.signs 66 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a596957661756075a17475b352b3a062a0814051762153219570b47021306097b087a7966175607575b352b3b273907380736073a162a062547150717621532132707130) = box27929_14_gram34_run64 :=
  run_from_eq row27929Orientation.signs 32 34 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a596957661756075a17475b352b3a062a0814051762153219570b47021306097b087a7966175607575b352b3b273907380736073a162a062547150717621532132707130 box27929_14_gram34_run0_eq (run_from_eq row27929Orientation.signs 32 2 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a5969576 box27929_14_gram34_run32_eq (box27929_14_gram34_run64_eq))

def box27929_14_gram34 : Tree 12 := .close 66 0x431040a94398a0b5ba744051b4a094a084a0a890a7909480ba50a740a5969576a0b5b0a5ba7475b3a062a08154714051762153219570a740213032105097a796a596957661756075a17475b352b3a062a0814051762153219570b47021306097b087a7966175607575b352b3b273907380736073a162a062547150717621532132707130
private theorem box27929_14_gram34_checked : box27929_14_gram34.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram34_run (by decide +kernel)

def box27929_14_gram32 : Tree 12 := .split 37 0x21303210a296617575b352b38193b273927350737163762153212130321075b352b3b27391626132a281532121303210a18452b3b27354319180213043b73297b3879783827380737130 0 7 (89433682052542) box27929_14_gram33 box27929_14_gram34
private theorem box27929_14_gram32_checked : box27929_14_gram32.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram32_run box27929_14_gram32_left_eq box27929_14_gram32_right_eq box27929_14_gram33_checked box27929_14_gram34_checked

def box27929_14_gram26 : Tree 12 := .split 0 0x0 3 7 (99733248854096) box27929_14_gram27 box27929_14_gram32
private theorem box27929_14_gram26_checked : box27929_14_gram26.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram26_run box27929_14_gram26_left_eq box27929_14_gram26_right_eq box27929_14_gram27_checked box27929_14_gram32_checked

def box27929_14_gram24 : Tree 12 := .split 10 0x3210213032102130321021303210213076533270 0 7 (73676652303603) box27929_14_gram25 box27929_14_gram26
private theorem box27929_14_gram24_checked : box27929_14_gram24.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram24_run box27929_14_gram24_left_eq box27929_14_gram24_right_eq box27929_14_gram25_checked box27929_14_gram26_checked

def box27929_14_gram2 : Tree 12 := .split 0 0x0 3 7 (77740127095028) box27929_14_gram3 box27929_14_gram24
theorem box27929_14_gram2_checked : box27929_14_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram2_run box27929_14_gram2_left_eq box27929_14_gram2_right_eq box27929_14_gram3_checked box27929_14_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
