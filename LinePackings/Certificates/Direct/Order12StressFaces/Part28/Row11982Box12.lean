module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11982_12_start : Option (Grid 12) := box11982_12_startRows.map Grid.ofRows
private theorem box11982_12_start_eq : (some (angleStart row11982Pattern row11982Cuts (208221114021707, 208590549928640))) = box11982_12_start := by decide +kernel

private def box11982_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_start.bind (run row11982Orientation.signs 32 0xb263b372607292b5b2637063b3726072b26381637063b372607276326132703260326170213053b7b376b2763276a2758763b26372637063b3726372607276327032603240313276b4956173b2637263706376323270))).map Grid.toRows)
private def box11982_12_gram0_run0 : Option (Grid 12) := box11982_12_gram0_run0Rows.map Grid.ofRows
private theorem box11982_12_gram0_run0_eq : (box11982_12_start.bind (run row11982Orientation.signs 32 0xb263b372607292b5b2637063b3726072b26381637063b372607276326132703260326170213053b7b376b2763276a2758763b26372637063b3726372607276327032603240313276b4956173b2637263706376323270)) = box11982_12_gram0_run0 := by decide +kernel

private def box11982_12_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram0_run0.bind (run row11982Orientation.signs 11 0xb263b372607292b5b2637063b3726072b26381637063))).map Grid.toRows)
private def box11982_12_gram0_run32 : Option (Grid 12) := box11982_12_gram0_run32Rows.map Grid.ofRows
private theorem box11982_12_gram0_run32_eq : (box11982_12_gram0_run0.bind (run row11982Orientation.signs 11 0xb263b372607292b5b2637063b3726072b26381637063)) = box11982_12_gram0_run32 := by decide +kernel

private theorem box11982_12_gram0_run : box11982_12_start.bind (run row11982Orientation.signs 43 0xb263b372607292b5b2637063b3726072b26381637063b372607276326132703260326170213053b7b376b2763276a2758763b26372637063b3726372607276327032603240313276b4956173b2637263706376323270) = box11982_12_gram0_run32 :=
  run_from_eq row11982Orientation.signs 32 11 0xb263b372607292b5b2637063b3726072b26381637063b372607276326132703260326170213053b7b376b2763276a2758763b26372637063b3726372607276327032603240313276b4956173b2637263706376323270 box11982_12_gram0_run0_eq (box11982_12_gram0_run32_eq)

private def box11982_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram0_run32 0 0 0 5 (99984219201520) false).map Grid.toRows)
private def box11982_12_gram0_left : Option (Grid 12) := box11982_12_gram0_leftRows.map Grid.ofRows
private theorem box11982_12_gram0_left_eq : splitChild? row11982Orientation.signs box11982_12_gram0_run32 0 0 0 5 (99984219201520) false = box11982_12_gram0_left := by decide +kernel

private def box11982_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram0_run32 0 0 0 5 (99984219201520) true).map Grid.toRows)
private def box11982_12_gram0_right : Option (Grid 12) := box11982_12_gram0_rightRows.map Grid.ofRows
private theorem box11982_12_gram0_right_eq : splitChild? row11982Orientation.signs box11982_12_gram0_run32 0 0 0 5 (99984219201520) true = box11982_12_gram0_right := by decide +kernel

private theorem box11982_12_gram1_run : box11982_12_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_12_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_12_gram0_left

private def box11982_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram0_left 0 0 3 5 (-135439543905171) false).map Grid.toRows)
private def box11982_12_gram1_left : Option (Grid 12) := box11982_12_gram1_leftRows.map Grid.ofRows
private theorem box11982_12_gram1_left_eq : splitChild? row11982Orientation.signs box11982_12_gram0_left 0 0 3 5 (-135439543905171) false = box11982_12_gram1_left := by decide +kernel

private def box11982_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram0_left 0 0 3 5 (-135439543905171) true).map Grid.toRows)
private def box11982_12_gram1_right : Option (Grid 12) := box11982_12_gram1_rightRows.map Grid.ofRows
private theorem box11982_12_gram1_right_eq : splitChild? row11982Orientation.signs box11982_12_gram0_left 0 0 3 5 (-135439543905171) true = box11982_12_gram1_right := by decide +kernel

private def box11982_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram1_left.bind (run row11982Orientation.signs 1 0x6532))).map Grid.toRows)
private def box11982_12_gram2_run0 : Option (Grid 12) := box11982_12_gram2_run0Rows.map Grid.ofRows
private theorem box11982_12_gram2_run0_eq : (box11982_12_gram1_left.bind (run row11982Orientation.signs 1 0x6532)) = box11982_12_gram2_run0 := by decide +kernel

private theorem box11982_12_gram2_run : box11982_12_gram1_left.bind (run row11982Orientation.signs 1 0x6532) = box11982_12_gram2_run0 :=
  box11982_12_gram2_run0_eq

private def box11982_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram2_run0 0 0 0 5 (63286190342989) false).map Grid.toRows)
private def box11982_12_gram2_left : Option (Grid 12) := box11982_12_gram2_leftRows.map Grid.ofRows
private theorem box11982_12_gram2_left_eq : splitChild? row11982Orientation.signs box11982_12_gram2_run0 0 0 0 5 (63286190342989) false = box11982_12_gram2_left := by decide +kernel

private def box11982_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram2_run0 0 0 0 5 (63286190342989) true).map Grid.toRows)
private def box11982_12_gram2_right : Option (Grid 12) := box11982_12_gram2_rightRows.map Grid.ofRows
private theorem box11982_12_gram2_right_eq : splitChild? row11982Orientation.signs box11982_12_gram2_run0 0 0 0 5 (63286190342989) true = box11982_12_gram2_right := by decide +kernel

private theorem box11982_12_gram3_run : box11982_12_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_12_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_12_gram2_left

private def box11982_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram2_left 0 0 3 5 (-171769612691671) false).map Grid.toRows)
private def box11982_12_gram3_left : Option (Grid 12) := box11982_12_gram3_leftRows.map Grid.ofRows
private theorem box11982_12_gram3_left_eq : splitChild? row11982Orientation.signs box11982_12_gram2_left 0 0 3 5 (-171769612691671) false = box11982_12_gram3_left := by decide +kernel

private def box11982_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram2_left 0 0 3 5 (-171769612691671) true).map Grid.toRows)
private def box11982_12_gram3_right : Option (Grid 12) := box11982_12_gram3_rightRows.map Grid.ofRows
private theorem box11982_12_gram3_right_eq : splitChild? row11982Orientation.signs box11982_12_gram2_left 0 0 3 5 (-171769612691671) true = box11982_12_gram3_right := by decide +kernel

private def box11982_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram3_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_12_gram4_run0 : Option (Grid 12) := box11982_12_gram4_run0Rows.map Grid.ofRows
private theorem box11982_12_gram4_run0_eq : (box11982_12_gram3_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_12_gram4_run0 := by decide +kernel

private theorem box11982_12_gram4_run : box11982_12_gram3_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_12_gram4_run0 :=
  box11982_12_gram4_run0_eq

def box11982_12_gram4 : Tree 12 := .close 1 0x5130
private theorem box11982_12_gram4_checked : box11982_12_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram4_run (by decide +kernel)

private def box11982_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram3_right.bind (run row11982Orientation.signs 3 0x8170a3758753))).map Grid.toRows)
private def box11982_12_gram5_run0 : Option (Grid 12) := box11982_12_gram5_run0Rows.map Grid.ofRows
private theorem box11982_12_gram5_run0_eq : (box11982_12_gram3_right.bind (run row11982Orientation.signs 3 0x8170a3758753)) = box11982_12_gram5_run0 := by decide +kernel

private theorem box11982_12_gram5_run : box11982_12_gram3_right.bind (run row11982Orientation.signs 3 0x8170a3758753) = box11982_12_gram5_run0 :=
  box11982_12_gram5_run0_eq

private def box11982_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram5_run0 0 0 0 5 (44937175913723) false).map Grid.toRows)
private def box11982_12_gram5_left : Option (Grid 12) := box11982_12_gram5_leftRows.map Grid.ofRows
private theorem box11982_12_gram5_left_eq : splitChild? row11982Orientation.signs box11982_12_gram5_run0 0 0 0 5 (44937175913723) false = box11982_12_gram5_left := by decide +kernel

private def box11982_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram5_run0 0 0 0 5 (44937175913723) true).map Grid.toRows)
private def box11982_12_gram5_right : Option (Grid 12) := box11982_12_gram5_rightRows.map Grid.ofRows
private theorem box11982_12_gram5_right_eq : splitChild? row11982Orientation.signs box11982_12_gram5_run0 0 0 0 5 (44937175913723) true = box11982_12_gram5_right := by decide +kernel

private def box11982_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram5_left.bind (run row11982Orientation.signs 2 0x51835120))).map Grid.toRows)
private def box11982_12_gram6_run0 : Option (Grid 12) := box11982_12_gram6_run0Rows.map Grid.ofRows
private theorem box11982_12_gram6_run0_eq : (box11982_12_gram5_left.bind (run row11982Orientation.signs 2 0x51835120)) = box11982_12_gram6_run0 := by decide +kernel

private theorem box11982_12_gram6_run : box11982_12_gram5_left.bind (run row11982Orientation.signs 2 0x51835120) = box11982_12_gram6_run0 :=
  box11982_12_gram6_run0_eq

private def box11982_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram6_run0 0 0 3 5 (-153604578298421) false).map Grid.toRows)
private def box11982_12_gram6_left : Option (Grid 12) := box11982_12_gram6_leftRows.map Grid.ofRows
private theorem box11982_12_gram6_left_eq : splitChild? row11982Orientation.signs box11982_12_gram6_run0 0 0 3 5 (-153604578298421) false = box11982_12_gram6_left := by decide +kernel

private def box11982_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram6_run0 0 0 3 5 (-153604578298421) true).map Grid.toRows)
private def box11982_12_gram6_right : Option (Grid 12) := box11982_12_gram6_rightRows.map Grid.ofRows
private theorem box11982_12_gram6_right_eq : splitChild? row11982Orientation.signs box11982_12_gram6_run0 0 0 3 5 (-153604578298421) true = box11982_12_gram6_right := by decide +kernel

private def box11982_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram6_left.bind (run row11982Orientation.signs 32 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a65291525132703254a1215063a897869286827591a451a4a154a183a6738273a253a6528150213096b57285a875a3755183827380738753a2537632653251326032325081505130))).map Grid.toRows)
private def box11982_12_gram7_run0 : Option (Grid 12) := box11982_12_gram7_run0Rows.map Grid.ofRows
private theorem box11982_12_gram7_run0_eq : (box11982_12_gram6_left.bind (run row11982Orientation.signs 32 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a65291525132703254a1215063a897869286827591a451a4a154a183a6738273a253a6528150213096b57285a875a3755183827380738753a2537632653251326032325081505130)) = box11982_12_gram7_run0 := by decide +kernel

private def box11982_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram7_run0.bind (run row11982Orientation.signs 32 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a652915251327032))).map Grid.toRows)
private def box11982_12_gram7_run32 : Option (Grid 12) := box11982_12_gram7_run32Rows.map Grid.ofRows
private theorem box11982_12_gram7_run32_eq : (box11982_12_gram7_run0.bind (run row11982Orientation.signs 32 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a652915251327032)) = box11982_12_gram7_run32 := by decide +kernel

private def box11982_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram7_run32.bind (run row11982Orientation.signs 13 0xa16464a3a6936493965243919251a94192319321915064b993a8))).map Grid.toRows)
private def box11982_12_gram7_run64 : Option (Grid 12) := box11982_12_gram7_run64Rows.map Grid.ofRows
private theorem box11982_12_gram7_run64_eq : (box11982_12_gram7_run32.bind (run row11982Orientation.signs 13 0xa16464a3a6936493965243919251a94192319321915064b993a8)) = box11982_12_gram7_run64 := by decide +kernel

private theorem box11982_12_gram7_run : box11982_12_gram6_left.bind (run row11982Orientation.signs 77 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a65291525132703254a1215063a897869286827591a451a4a154a183a6738273a253a6528150213096b57285a875a3755183827380738753a2537632653251326032325081505130) = box11982_12_gram7_run64 :=
  run_from_eq row11982Orientation.signs 32 45 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a65291525132703254a1215063a897869286827591a451a4a154a183a6738273a253a6528150213096b57285a875a3755183827380738753a2537632653251326032325081505130 box11982_12_gram7_run0_eq (run_from_eq row11982Orientation.signs 32 13 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a652915251327032 box11982_12_gram7_run32_eq (box11982_12_gram7_run64_eq))

def box11982_12_gram7 : Tree 12 := .close 77 0xa16464a3a6936493965243919251a94192319321915064b993a8619892868275906591a465736132a941813063a8a986907660859132965093509085a154a673657380739051903163a893b6a6737263b372a65291525132703254a1215063a897869286827591a451a4a154a183a6738273a253a6528150213096b57285a875a3755183827380738753a2537632653251326032325081505130
private theorem box11982_12_gram7_checked : box11982_12_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram7_run (by decide +kernel)

private def box11982_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram6_right.bind (run row11982Orientation.signs 32 0x91a451a4a183815051a4a183815051a4a183815051a4a183815051a4a183917281509286907651a4a183a2536052817096879786827690857085a875a37593756573827380738753))).map Grid.toRows)
private def box11982_12_gram8_run0 : Option (Grid 12) := box11982_12_gram8_run0Rows.map Grid.ofRows
private theorem box11982_12_gram8_run0_eq : (box11982_12_gram6_right.bind (run row11982Orientation.signs 32 0x91a451a4a183815051a4a183815051a4a183815051a4a183815051a4a183917281509286907651a4a183a2536052817096879786827690857085a875a37593756573827380738753)) = box11982_12_gram8_run0 := by decide +kernel

private def box11982_12_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram8_run0.bind (run row11982Orientation.signs 4 0x91a451a4a1838150))).map Grid.toRows)
private def box11982_12_gram8_run32 : Option (Grid 12) := box11982_12_gram8_run32Rows.map Grid.ofRows
private theorem box11982_12_gram8_run32_eq : (box11982_12_gram8_run0.bind (run row11982Orientation.signs 4 0x91a451a4a1838150)) = box11982_12_gram8_run32 := by decide +kernel

private theorem box11982_12_gram8_run : box11982_12_gram6_right.bind (run row11982Orientation.signs 36 0x91a451a4a183815051a4a183815051a4a183815051a4a183815051a4a183917281509286907651a4a183a2536052817096879786827690857085a875a37593756573827380738753) = box11982_12_gram8_run32 :=
  run_from_eq row11982Orientation.signs 32 4 0x91a451a4a183815051a4a183815051a4a183815051a4a183815051a4a183917281509286907651a4a183a2536052817096879786827690857085a875a37593756573827380738753 box11982_12_gram8_run0_eq (box11982_12_gram8_run32_eq)

private def box11982_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram8_run32 0 0 0 5 (35762668699090) false).map Grid.toRows)
private def box11982_12_gram8_left : Option (Grid 12) := box11982_12_gram8_leftRows.map Grid.ofRows
private theorem box11982_12_gram8_left_eq : splitChild? row11982Orientation.signs box11982_12_gram8_run32 0 0 0 5 (35762668699090) false = box11982_12_gram8_left := by decide +kernel

private def box11982_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram8_run32 0 0 0 5 (35762668699090) true).map Grid.toRows)
private def box11982_12_gram8_right : Option (Grid 12) := box11982_12_gram8_rightRows.map Grid.ofRows
private theorem box11982_12_gram8_right_eq : splitChild? row11982Orientation.signs box11982_12_gram8_run32 0 0 0 5 (35762668699090) true = box11982_12_gram8_right := by decide +kernel

private def box11982_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram8_left.bind (run row11982Orientation.signs 9 0x91a4a1838153a95291529251215051305120))).map Grid.toRows)
private def box11982_12_gram9_run0 : Option (Grid 12) := box11982_12_gram9_run0Rows.map Grid.ofRows
private theorem box11982_12_gram9_run0_eq : (box11982_12_gram8_left.bind (run row11982Orientation.signs 9 0x91a4a1838153a95291529251215051305120)) = box11982_12_gram9_run0 := by decide +kernel

private theorem box11982_12_gram9_run : box11982_12_gram8_left.bind (run row11982Orientation.signs 9 0x91a4a1838153a95291529251215051305120) = box11982_12_gram9_run0 :=
  box11982_12_gram9_run0_eq

def box11982_12_gram9 : Tree 12 := .close 9 0x91a4a1838153a95291529251215051305120
private theorem box11982_12_gram9_checked : box11982_12_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram9_run (by decide +kernel)

private def box11982_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram8_right.bind (run row11982Orientation.signs 32 0xa194915292519231a95091502150213051203210a075906591a451a4a183653270326032905190318150215021305120321091a451a4a18391528150215021305120321051a4a18380737032815021502130321051a4a183a05381502150))).map Grid.toRows)
private def box11982_12_gram10_run0 : Option (Grid 12) := box11982_12_gram10_run0Rows.map Grid.ofRows
private theorem box11982_12_gram10_run0_eq : (box11982_12_gram8_right.bind (run row11982Orientation.signs 32 0xa194915292519231a95091502150213051203210a075906591a451a4a183653270326032905190318150215021305120321091a451a4a18391528150215021305120321051a4a18380737032815021502130321051a4a183a05381502150)) = box11982_12_gram10_run0 := by decide +kernel

private def box11982_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram10_run0.bind (run row11982Orientation.signs 15 0xa194915292519231a95091502150213051203210a075906591a451a4a183))).map Grid.toRows)
private def box11982_12_gram10_run32 : Option (Grid 12) := box11982_12_gram10_run32Rows.map Grid.ofRows
private theorem box11982_12_gram10_run32_eq : (box11982_12_gram10_run0.bind (run row11982Orientation.signs 15 0xa194915292519231a95091502150213051203210a075906591a451a4a183)) = box11982_12_gram10_run32 := by decide +kernel

private theorem box11982_12_gram10_run : box11982_12_gram8_right.bind (run row11982Orientation.signs 47 0xa194915292519231a95091502150213051203210a075906591a451a4a183653270326032905190318150215021305120321091a451a4a18391528150215021305120321051a4a18380737032815021502130321051a4a183a05381502150) = box11982_12_gram10_run32 :=
  run_from_eq row11982Orientation.signs 32 15 0xa194915292519231a95091502150213051203210a075906591a451a4a183653270326032905190318150215021305120321091a451a4a18391528150215021305120321051a4a18380737032815021502130321051a4a183a05381502150 box11982_12_gram10_run0_eq (box11982_12_gram10_run32_eq)

def box11982_12_gram10 : Tree 12 := .close 47 0xa194915292519231a95091502150213051203210a075906591a451a4a183653270326032905190318150215021305120321091a451a4a18391528150215021305120321051a4a18380737032815021502130321051a4a183a05381502150
private theorem box11982_12_gram10_checked : box11982_12_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram10_run (by decide +kernel)

def box11982_12_gram8 : Tree 12 := .split 36 0x91a451a4a183815051a4a183815051a4a183815051a4a183815051a4a183917281509286907651a4a183a2536052817096879786827690857085a875a37593756573827380738753 0 5 (35762668699090) box11982_12_gram9 box11982_12_gram10
private theorem box11982_12_gram8_checked : box11982_12_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram8_run box11982_12_gram8_left_eq box11982_12_gram8_right_eq box11982_12_gram9_checked box11982_12_gram10_checked

def box11982_12_gram6 : Tree 12 := .split 2 0x51835120 3 5 (-153604578298421) box11982_12_gram7 box11982_12_gram8
private theorem box11982_12_gram6_checked : box11982_12_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram6_run box11982_12_gram6_left_eq box11982_12_gram6_right_eq box11982_12_gram7_checked box11982_12_gram8_checked

private theorem box11982_12_gram11_run : box11982_12_gram5_right.bind (run row11982Orientation.signs 0 0x0) = box11982_12_gram5_right :=
  run_from_zero row11982Orientation.signs 0 box11982_12_gram5_right

private def box11982_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram5_right 0 0 3 5 (-153604578298421) false).map Grid.toRows)
private def box11982_12_gram11_left : Option (Grid 12) := box11982_12_gram11_leftRows.map Grid.ofRows
private theorem box11982_12_gram11_left_eq : splitChild? row11982Orientation.signs box11982_12_gram5_right 0 0 3 5 (-153604578298421) false = box11982_12_gram11_left := by decide +kernel

private def box11982_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram5_right 0 0 3 5 (-153604578298421) true).map Grid.toRows)
private def box11982_12_gram11_right : Option (Grid 12) := box11982_12_gram11_rightRows.map Grid.ofRows
private theorem box11982_12_gram11_right_eq : splitChild? row11982Orientation.signs box11982_12_gram5_right 0 0 3 5 (-153604578298421) true = box11982_12_gram11_right := by decide +kernel

private def box11982_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram11_left.bind (run row11982Orientation.signs 32 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052432154a0658081307130513021304210928696b542a5a875a3758275a07570835083827380738753a253a0537053605276326532405140314350325021505130))).map Grid.toRows)
private def box11982_12_gram12_run0 : Option (Grid 12) := box11982_12_gram12_run0Rows.map Grid.ofRows
private theorem box11982_12_gram12_run0_eq : (box11982_12_gram11_left.bind (run row11982Orientation.signs 32 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052432154a0658081307130513021304210928696b542a5a875a3758275a07570835083827380738753a253a0537053605276326532405140314350325021505130)) = box11982_12_gram12_run0 := by decide +kernel

private def box11982_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram12_run0.bind (run row11982Orientation.signs 18 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052))).map Grid.toRows)
private def box11982_12_gram12_run32 : Option (Grid 12) := box11982_12_gram12_run32Rows.map Grid.ofRows
private theorem box11982_12_gram12_run32_eq : (box11982_12_gram12_run0.bind (run row11982Orientation.signs 18 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052)) = box11982_12_gram12_run32 := by decide +kernel

private theorem box11982_12_gram12_run : box11982_12_gram11_left.bind (run row11982Orientation.signs 50 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052432154a0658081307130513021304210928696b542a5a875a3758275a07570835083827380738753a253a0537053605276326532405140314350325021505130) = box11982_12_gram12_run32 :=
  run_from_eq row11982Orientation.signs 32 18 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052432154a0658081307130513021304210928696b542a5a875a3758275a07570835083827380738753a253a0537053605276326532405140314350325021505130 box11982_12_gram12_run0_eq (box11982_12_gram12_run32_eq)

def box11982_12_gram12 : Tree 12 := .close 50 0xa651a641652161706450215064986198a17591a451a4a15484a3a183a652645291526052432154a0658081307130513021304210928696b542a5a875a3758275a07570835083827380738753a253a0537053605276326532405140314350325021505130
private theorem box11982_12_gram12_checked : box11982_12_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram12_run (by decide +kernel)

private def box11982_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram11_right.bind (run row11982Orientation.signs 19 0x51a4a183928690769085a05381709687978682767085a875a375937570836573827380738753))).map Grid.toRows)
private def box11982_12_gram13_run0 : Option (Grid 12) := box11982_12_gram13_run0Rows.map Grid.ofRows
private theorem box11982_12_gram13_run0_eq : (box11982_12_gram11_right.bind (run row11982Orientation.signs 19 0x51a4a183928690769085a05381709687978682767085a875a375937570836573827380738753)) = box11982_12_gram13_run0 := by decide +kernel

private theorem box11982_12_gram13_run : box11982_12_gram11_right.bind (run row11982Orientation.signs 19 0x51a4a183928690769085a05381709687978682767085a875a375937570836573827380738753) = box11982_12_gram13_run0 :=
  box11982_12_gram13_run0_eq

private def box11982_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram13_run0 0 0 0 5 (54111683128356) false).map Grid.toRows)
private def box11982_12_gram13_left : Option (Grid 12) := box11982_12_gram13_leftRows.map Grid.ofRows
private theorem box11982_12_gram13_left_eq : splitChild? row11982Orientation.signs box11982_12_gram13_run0 0 0 0 5 (54111683128356) false = box11982_12_gram13_left := by decide +kernel

private def box11982_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram13_run0 0 0 0 5 (54111683128356) true).map Grid.toRows)
private def box11982_12_gram13_right : Option (Grid 12) := box11982_12_gram13_rightRows.map Grid.ofRows
private theorem box11982_12_gram13_right_eq : splitChild? row11982Orientation.signs box11982_12_gram13_run0 0 0 0 5 (54111683128356) true = box11982_12_gram13_right := by decide +kernel

private def box11982_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram13_left.bind (run row11982Orientation.signs 15 0xa194a950915090519031a18391528150a075906591a451a4a18381505130))).map Grid.toRows)
private def box11982_12_gram14_run0 : Option (Grid 12) := box11982_12_gram14_run0Rows.map Grid.ofRows
private theorem box11982_12_gram14_run0_eq : (box11982_12_gram13_left.bind (run row11982Orientation.signs 15 0xa194a950915090519031a18391528150a075906591a451a4a18381505130)) = box11982_12_gram14_run0 := by decide +kernel

private theorem box11982_12_gram14_run : box11982_12_gram13_left.bind (run row11982Orientation.signs 15 0xa194a950915090519031a18391528150a075906591a451a4a18381505130) = box11982_12_gram14_run0 :=
  box11982_12_gram14_run0_eq

def box11982_12_gram14 : Tree 12 := .close 15 0xa194a950915090519031a18391528150a075906591a451a4a18381505130
private theorem box11982_12_gram14_checked : box11982_12_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram14_run (by decide +kernel)

private def box11982_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram13_right.bind (run row11982Orientation.signs 12 0x9052925190519231903191a451a4a1839152815021505130))).map Grid.toRows)
private def box11982_12_gram15_run0 : Option (Grid 12) := box11982_12_gram15_run0Rows.map Grid.ofRows
private theorem box11982_12_gram15_run0_eq : (box11982_12_gram13_right.bind (run row11982Orientation.signs 12 0x9052925190519231903191a451a4a1839152815021505130)) = box11982_12_gram15_run0 := by decide +kernel

private theorem box11982_12_gram15_run : box11982_12_gram13_right.bind (run row11982Orientation.signs 12 0x9052925190519231903191a451a4a1839152815021505130) = box11982_12_gram15_run0 :=
  box11982_12_gram15_run0_eq

def box11982_12_gram15 : Tree 12 := .close 12 0x9052925190519231903191a451a4a1839152815021505130
private theorem box11982_12_gram15_checked : box11982_12_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram15_run (by decide +kernel)

def box11982_12_gram13 : Tree 12 := .split 19 0x51a4a183928690769085a05381709687978682767085a875a375937570836573827380738753 0 5 (54111683128356) box11982_12_gram14 box11982_12_gram15
private theorem box11982_12_gram13_checked : box11982_12_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram13_run box11982_12_gram13_left_eq box11982_12_gram13_right_eq box11982_12_gram14_checked box11982_12_gram15_checked

def box11982_12_gram11 : Tree 12 := .split 0 0x0 3 5 (-153604578298421) box11982_12_gram12 box11982_12_gram13
private theorem box11982_12_gram11_checked : box11982_12_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram11_run box11982_12_gram11_left_eq box11982_12_gram11_right_eq box11982_12_gram12_checked box11982_12_gram13_checked

def box11982_12_gram5 : Tree 12 := .split 3 0x8170a3758753 0 5 (44937175913723) box11982_12_gram6 box11982_12_gram11
private theorem box11982_12_gram5_checked : box11982_12_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram5_run box11982_12_gram5_left_eq box11982_12_gram5_right_eq box11982_12_gram6_checked box11982_12_gram11_checked

def box11982_12_gram3 : Tree 12 := .split 0 0x0 3 5 (-171769612691671) box11982_12_gram4 box11982_12_gram5
private theorem box11982_12_gram3_checked : box11982_12_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram3_run box11982_12_gram3_left_eq box11982_12_gram3_right_eq box11982_12_gram4_checked box11982_12_gram5_checked

private def box11982_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram2_right.bind (run row11982Orientation.signs 1 0x6052))).map Grid.toRows)
private def box11982_12_gram16_run0 : Option (Grid 12) := box11982_12_gram16_run0Rows.map Grid.ofRows
private theorem box11982_12_gram16_run0_eq : (box11982_12_gram2_right.bind (run row11982Orientation.signs 1 0x6052)) = box11982_12_gram16_run0 := by decide +kernel

private theorem box11982_12_gram16_run : box11982_12_gram2_right.bind (run row11982Orientation.signs 1 0x6052) = box11982_12_gram16_run0 :=
  box11982_12_gram16_run0_eq

private def box11982_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram16_run0 0 0 3 5 (-162655754953404) false).map Grid.toRows)
private def box11982_12_gram16_left : Option (Grid 12) := box11982_12_gram16_leftRows.map Grid.ofRows
private theorem box11982_12_gram16_left_eq : splitChild? row11982Orientation.signs box11982_12_gram16_run0 0 0 3 5 (-162655754953404) false = box11982_12_gram16_left := by decide +kernel

private def box11982_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram16_run0 0 0 3 5 (-162655754953404) true).map Grid.toRows)
private def box11982_12_gram16_right : Option (Grid 12) := box11982_12_gram16_rightRows.map Grid.ofRows
private theorem box11982_12_gram16_right_eq : splitChild? row11982Orientation.signs box11982_12_gram16_run0 0 0 3 5 (-162655754953404) true = box11982_12_gram16_right := by decide +kernel

private def box11982_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram16_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_12_gram17_run0 : Option (Grid 12) := box11982_12_gram17_run0Rows.map Grid.ofRows
private theorem box11982_12_gram17_run0_eq : (box11982_12_gram16_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_12_gram17_run0 := by decide +kernel

private theorem box11982_12_gram17_run : box11982_12_gram16_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_12_gram17_run0 :=
  box11982_12_gram17_run0_eq

def box11982_12_gram17 : Tree 12 := .close 1 0x5130
private theorem box11982_12_gram17_checked : box11982_12_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram17_run (by decide +kernel)

private def box11982_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram16_right.bind (run row11982Orientation.signs 17 0x92b6907691a451a4a183a05360728170968797869085a875a3757083657387537053))).map Grid.toRows)
private def box11982_12_gram18_run0 : Option (Grid 12) := box11982_12_gram18_run0Rows.map Grid.ofRows
private theorem box11982_12_gram18_run0_eq : (box11982_12_gram16_right.bind (run row11982Orientation.signs 17 0x92b6907691a451a4a183a05360728170968797869085a875a3757083657387537053)) = box11982_12_gram18_run0 := by decide +kernel

private theorem box11982_12_gram18_run : box11982_12_gram16_right.bind (run row11982Orientation.signs 17 0x92b6907691a451a4a183a05360728170968797869085a875a3757083657387537053) = box11982_12_gram18_run0 :=
  box11982_12_gram18_run0_eq

private def box11982_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram18_run0 0 0 0 5 (81635204772254) false).map Grid.toRows)
private def box11982_12_gram18_left : Option (Grid 12) := box11982_12_gram18_leftRows.map Grid.ofRows
private theorem box11982_12_gram18_left_eq : splitChild? row11982Orientation.signs box11982_12_gram18_run0 0 0 0 5 (81635204772254) false = box11982_12_gram18_left := by decide +kernel

private def box11982_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram18_run0 0 0 0 5 (81635204772254) true).map Grid.toRows)
private def box11982_12_gram18_right : Option (Grid 12) := box11982_12_gram18_rightRows.map Grid.ofRows
private theorem box11982_12_gram18_right_eq : splitChild? row11982Orientation.signs box11982_12_gram18_run0 0 0 0 5 (81635204772254) true = box11982_12_gram18_right := by decide +kernel

private def box11982_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram18_left.bind (run row11982Orientation.signs 15 0x7610619891a4a950905190414031a0759065915260524051435021505130))).map Grid.toRows)
private def box11982_12_gram19_run0 : Option (Grid 12) := box11982_12_gram19_run0Rows.map Grid.ofRows
private theorem box11982_12_gram19_run0_eq : (box11982_12_gram18_left.bind (run row11982Orientation.signs 15 0x7610619891a4a950905190414031a0759065915260524051435021505130)) = box11982_12_gram19_run0 := by decide +kernel

private theorem box11982_12_gram19_run : box11982_12_gram18_left.bind (run row11982Orientation.signs 15 0x7610619891a4a950905190414031a0759065915260524051435021505130) = box11982_12_gram19_run0 :=
  box11982_12_gram19_run0_eq

def box11982_12_gram19 : Tree 12 := .close 15 0x7610619891a4a950905190414031a0759065915260524051435021505130
private theorem box11982_12_gram19_checked : box11982_12_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram19_run (by decide +kernel)

private def box11982_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram18_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_12_gram20_run0 : Option (Grid 12) := box11982_12_gram20_run0Rows.map Grid.ofRows
private theorem box11982_12_gram20_run0_eq : (box11982_12_gram18_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_12_gram20_run0 := by decide +kernel

private theorem box11982_12_gram20_run : box11982_12_gram18_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_12_gram20_run0 :=
  box11982_12_gram20_run0_eq

def box11982_12_gram20 : Tree 12 := .close 1 0x5130
private theorem box11982_12_gram20_checked : box11982_12_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram20_run (by decide +kernel)

def box11982_12_gram18 : Tree 12 := .split 17 0x92b6907691a451a4a183a05360728170968797869085a875a3757083657387537053 0 5 (81635204772254) box11982_12_gram19 box11982_12_gram20
private theorem box11982_12_gram18_checked : box11982_12_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram18_run box11982_12_gram18_left_eq box11982_12_gram18_right_eq box11982_12_gram19_checked box11982_12_gram20_checked

def box11982_12_gram16 : Tree 12 := .split 1 0x6052 3 5 (-162655754953404) box11982_12_gram17 box11982_12_gram18
private theorem box11982_12_gram16_checked : box11982_12_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram16_run box11982_12_gram16_left_eq box11982_12_gram16_right_eq box11982_12_gram17_checked box11982_12_gram18_checked

def box11982_12_gram2 : Tree 12 := .split 1 0x6532 0 5 (63286190342989) box11982_12_gram3 box11982_12_gram16
private theorem box11982_12_gram2_checked : box11982_12_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram2_run box11982_12_gram2_left_eq box11982_12_gram2_right_eq box11982_12_gram3_checked box11982_12_gram16_checked

private def box11982_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968793758753))).map Grid.toRows)
private def box11982_12_gram21_run0 : Option (Grid 12) := box11982_12_gram21_run0Rows.map Grid.ofRows
private theorem box11982_12_gram21_run0_eq : (box11982_12_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968793758753)) = box11982_12_gram21_run0 := by decide +kernel

private theorem box11982_12_gram21_run : box11982_12_gram1_right.bind (run row11982Orientation.signs 4 0x92b6968793758753) = box11982_12_gram21_run0 :=
  box11982_12_gram21_run0_eq

private def box11982_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram21_run0 0 0 0 5 (63286190342989) false).map Grid.toRows)
private def box11982_12_gram21_left : Option (Grid 12) := box11982_12_gram21_leftRows.map Grid.ofRows
private theorem box11982_12_gram21_left_eq : splitChild? row11982Orientation.signs box11982_12_gram21_run0 0 0 0 5 (63286190342989) false = box11982_12_gram21_left := by decide +kernel

private def box11982_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram21_run0 0 0 0 5 (63286190342989) true).map Grid.toRows)
private def box11982_12_gram21_right : Option (Grid 12) := box11982_12_gram21_rightRows.map Grid.ofRows
private theorem box11982_12_gram21_right_eq : splitChild? row11982Orientation.signs box11982_12_gram21_run0 0 0 0 5 (63286190342989) true = box11982_12_gram21_right := by decide +kernel

private def box11982_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram21_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_12_gram22_run0 : Option (Grid 12) := box11982_12_gram22_run0Rows.map Grid.ofRows
private theorem box11982_12_gram22_run0_eq : (box11982_12_gram21_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_12_gram22_run0 := by decide +kernel

private theorem box11982_12_gram22_run : box11982_12_gram21_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_12_gram22_run0 :=
  box11982_12_gram22_run0_eq

private def box11982_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram22_run0 0 0 3 5 (-99109475118671) false).map Grid.toRows)
private def box11982_12_gram22_left : Option (Grid 12) := box11982_12_gram22_leftRows.map Grid.ofRows
private theorem box11982_12_gram22_left_eq : splitChild? row11982Orientation.signs box11982_12_gram22_run0 0 0 3 5 (-99109475118671) false = box11982_12_gram22_left := by decide +kernel

private def box11982_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram22_run0 0 0 3 5 (-99109475118671) true).map Grid.toRows)
private def box11982_12_gram22_right : Option (Grid 12) := box11982_12_gram22_rightRows.map Grid.ofRows
private theorem box11982_12_gram22_right_eq : splitChild? row11982Orientation.signs box11982_12_gram22_run0 0 0 3 5 (-99109475118671) true = box11982_12_gram22_right := by decide +kernel

private def box11982_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram22_left.bind (run row11982Orientation.signs 2 0x70858753))).map Grid.toRows)
private def box11982_12_gram23_run0 : Option (Grid 12) := box11982_12_gram23_run0Rows.map Grid.ofRows
private theorem box11982_12_gram23_run0_eq : (box11982_12_gram22_left.bind (run row11982Orientation.signs 2 0x70858753)) = box11982_12_gram23_run0 := by decide +kernel

private theorem box11982_12_gram23_run : box11982_12_gram22_left.bind (run row11982Orientation.signs 2 0x70858753) = box11982_12_gram23_run0 :=
  box11982_12_gram23_run0_eq

private def box11982_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram23_run0 0 0 0 5 (44937175913723) false).map Grid.toRows)
private def box11982_12_gram23_left : Option (Grid 12) := box11982_12_gram23_leftRows.map Grid.ofRows
private theorem box11982_12_gram23_left_eq : splitChild? row11982Orientation.signs box11982_12_gram23_run0 0 0 0 5 (44937175913723) false = box11982_12_gram23_left := by decide +kernel

private def box11982_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram23_run0 0 0 0 5 (44937175913723) true).map Grid.toRows)
private def box11982_12_gram23_right : Option (Grid 12) := box11982_12_gram23_rightRows.map Grid.ofRows
private theorem box11982_12_gram23_right_eq : splitChild? row11982Orientation.signs box11982_12_gram23_run0 0 0 0 5 (44937175913723) true = box11982_12_gram23_right := by decide +kernel

private def box11982_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram23_left.bind (run row11982Orientation.signs 18 0xa194a9839372935291529251a94121303210a175915221505130a8755183817087505120))).map Grid.toRows)
private def box11982_12_gram24_run0 : Option (Grid 12) := box11982_12_gram24_run0Rows.map Grid.ofRows
private theorem box11982_12_gram24_run0_eq : (box11982_12_gram23_left.bind (run row11982Orientation.signs 18 0xa194a9839372935291529251a94121303210a175915221505130a8755183817087505120)) = box11982_12_gram24_run0 := by decide +kernel

private theorem box11982_12_gram24_run : box11982_12_gram23_left.bind (run row11982Orientation.signs 18 0xa194a9839372935291529251a94121303210a175915221505130a8755183817087505120) = box11982_12_gram24_run0 :=
  box11982_12_gram24_run0_eq

def box11982_12_gram24 : Tree 12 := .close 18 0xa194a9839372935291529251a94121303210a175915221505130a8755183817087505120
private theorem box11982_12_gram24_checked : box11982_12_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram24_run (by decide +kernel)

private theorem box11982_12_gram25_run : box11982_12_gram23_right.bind (run row11982Orientation.signs 0 0x0) = box11982_12_gram23_right :=
  run_from_zero row11982Orientation.signs 0 box11982_12_gram23_right

private def box11982_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram23_right 0 0 3 5 (-117274509511921) false).map Grid.toRows)
private def box11982_12_gram25_left : Option (Grid 12) := box11982_12_gram25_leftRows.map Grid.ofRows
private theorem box11982_12_gram25_left_eq : splitChild? row11982Orientation.signs box11982_12_gram23_right 0 0 3 5 (-117274509511921) false = box11982_12_gram25_left := by decide +kernel

private def box11982_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram23_right 0 0 3 5 (-117274509511921) true).map Grid.toRows)
private def box11982_12_gram25_right : Option (Grid 12) := box11982_12_gram25_rightRows.map Grid.ofRows
private theorem box11982_12_gram25_right_eq : splitChild? row11982Orientation.signs box11982_12_gram23_right 0 0 3 5 (-117274509511921) true = box11982_12_gram25_right := by decide +kernel

private def box11982_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram25_left.bind (run row11982Orientation.signs 21 0x923193212130321021979286728591a4a1838273a9539172817096879786827693857085a875a3758753))).map Grid.toRows)
private def box11982_12_gram26_run0 : Option (Grid 12) := box11982_12_gram26_run0Rows.map Grid.ofRows
private theorem box11982_12_gram26_run0_eq : (box11982_12_gram25_left.bind (run row11982Orientation.signs 21 0x923193212130321021979286728591a4a1838273a9539172817096879786827693857085a875a3758753)) = box11982_12_gram26_run0 := by decide +kernel

private theorem box11982_12_gram26_run : box11982_12_gram25_left.bind (run row11982Orientation.signs 21 0x923193212130321021979286728591a4a1838273a9539172817096879786827693857085a875a3758753) = box11982_12_gram26_run0 :=
  box11982_12_gram26_run0_eq

def box11982_12_gram26 : Tree 12 := .close 21 0x923193212130321021979286728591a4a1838273a9539172817096879786827693857085a875a3758753
private theorem box11982_12_gram26_checked : box11982_12_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram26_run (by decide +kernel)

private def box11982_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram25_right.bind (run row11982Orientation.signs 14 0xa194a983a1839152815021505130a875a37593759365518365738753))).map Grid.toRows)
private def box11982_12_gram27_run0 : Option (Grid 12) := box11982_12_gram27_run0Rows.map Grid.ofRows
private theorem box11982_12_gram27_run0_eq : (box11982_12_gram25_right.bind (run row11982Orientation.signs 14 0xa194a983a1839152815021505130a875a37593759365518365738753)) = box11982_12_gram27_run0 := by decide +kernel

private theorem box11982_12_gram27_run : box11982_12_gram25_right.bind (run row11982Orientation.signs 14 0xa194a983a1839152815021505130a875a37593759365518365738753) = box11982_12_gram27_run0 :=
  box11982_12_gram27_run0_eq

def box11982_12_gram27 : Tree 12 := .close 14 0xa194a983a1839152815021505130a875a37593759365518365738753
private theorem box11982_12_gram27_checked : box11982_12_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram27_run (by decide +kernel)

def box11982_12_gram25 : Tree 12 := .split 0 0x0 3 5 (-117274509511921) box11982_12_gram26 box11982_12_gram27
private theorem box11982_12_gram25_checked : box11982_12_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram25_run box11982_12_gram25_left_eq box11982_12_gram25_right_eq box11982_12_gram26_checked box11982_12_gram27_checked

def box11982_12_gram23 : Tree 12 := .split 2 0x70858753 0 5 (44937175913723) box11982_12_gram24 box11982_12_gram25
private theorem box11982_12_gram23_checked : box11982_12_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram23_run box11982_12_gram23_left_eq box11982_12_gram23_right_eq box11982_12_gram24_checked box11982_12_gram25_checked

private def box11982_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram22_right.bind (run row11982Orientation.signs 10 0x7386639576859375936565836573875396536532))).map Grid.toRows)
private def box11982_12_gram28_run0 : Option (Grid 12) := box11982_12_gram28_run0Rows.map Grid.ofRows
private theorem box11982_12_gram28_run0_eq : (box11982_12_gram22_right.bind (run row11982Orientation.signs 10 0x7386639576859375936565836573875396536532)) = box11982_12_gram28_run0 := by decide +kernel

private theorem box11982_12_gram28_run : box11982_12_gram22_right.bind (run row11982Orientation.signs 10 0x7386639576859375936565836573875396536532) = box11982_12_gram28_run0 :=
  box11982_12_gram28_run0_eq

def box11982_12_gram28 : Tree 12 := .close 10 0x7386639576859375936565836573875396536532
private theorem box11982_12_gram28_checked : box11982_12_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram28_run (by decide +kernel)

def box11982_12_gram22 : Tree 12 := .split 1 0x5120 3 5 (-99109475118671) box11982_12_gram23 box11982_12_gram28
private theorem box11982_12_gram22_checked : box11982_12_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram22_run box11982_12_gram22_left_eq box11982_12_gram22_right_eq box11982_12_gram23_checked box11982_12_gram28_checked

private theorem box11982_12_gram29_run : box11982_12_gram21_right.bind (run row11982Orientation.signs 0 0x0) = box11982_12_gram21_right :=
  run_from_zero row11982Orientation.signs 0 box11982_12_gram21_right

private def box11982_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram21_right 0 0 3 5 (-99109475118671) false).map Grid.toRows)
private def box11982_12_gram29_left : Option (Grid 12) := box11982_12_gram29_leftRows.map Grid.ofRows
private theorem box11982_12_gram29_left_eq : splitChild? row11982Orientation.signs box11982_12_gram21_right 0 0 3 5 (-99109475118671) false = box11982_12_gram29_left := by decide +kernel

private def box11982_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram21_right 0 0 3 5 (-99109475118671) true).map Grid.toRows)
private def box11982_12_gram29_right : Option (Grid 12) := box11982_12_gram29_rightRows.map Grid.ofRows
private theorem box11982_12_gram29_right_eq : splitChild? row11982Orientation.signs box11982_12_gram21_right 0 0 3 5 (-99109475118671) true = box11982_12_gram29_right := by decide +kernel

private def box11982_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram29_left.bind (run row11982Orientation.signs 7 0x9687978682769385a875a3758753))).map Grid.toRows)
private def box11982_12_gram30_run0 : Option (Grid 12) := box11982_12_gram30_run0Rows.map Grid.ofRows
private theorem box11982_12_gram30_run0_eq : (box11982_12_gram29_left.bind (run row11982Orientation.signs 7 0x9687978682769385a875a3758753)) = box11982_12_gram30_run0 := by decide +kernel

private theorem box11982_12_gram30_run : box11982_12_gram29_left.bind (run row11982Orientation.signs 7 0x9687978682769385a875a3758753) = box11982_12_gram30_run0 :=
  box11982_12_gram30_run0_eq

private def box11982_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram30_run0 0 0 0 5 (81635204772254) false).map Grid.toRows)
private def box11982_12_gram30_left : Option (Grid 12) := box11982_12_gram30_leftRows.map Grid.ofRows
private theorem box11982_12_gram30_left_eq : splitChild? row11982Orientation.signs box11982_12_gram30_run0 0 0 0 5 (81635204772254) false = box11982_12_gram30_left := by decide +kernel

private def box11982_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram30_run0 0 0 0 5 (81635204772254) true).map Grid.toRows)
private def box11982_12_gram30_right : Option (Grid 12) := box11982_12_gram30_rightRows.map Grid.ofRows
private theorem box11982_12_gram30_right_eq : splitChild? row11982Orientation.signs box11982_12_gram30_run0 0 0 0 5 (81635204772254) true = box11982_12_gram30_right := by decide +kernel

private def box11982_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram30_left.bind (run row11982Orientation.signs 1 0x8250))).map Grid.toRows)
private def box11982_12_gram31_run0 : Option (Grid 12) := box11982_12_gram31_run0Rows.map Grid.ofRows
private theorem box11982_12_gram31_run0_eq : (box11982_12_gram30_left.bind (run row11982Orientation.signs 1 0x8250)) = box11982_12_gram31_run0 := by decide +kernel

private theorem box11982_12_gram31_run : box11982_12_gram30_left.bind (run row11982Orientation.signs 1 0x8250) = box11982_12_gram31_run0 :=
  box11982_12_gram31_run0_eq

private def box11982_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram31_run0 0 0 3 5 (-117274509511921) false).map Grid.toRows)
private def box11982_12_gram31_left : Option (Grid 12) := box11982_12_gram31_leftRows.map Grid.ofRows
private theorem box11982_12_gram31_left_eq : splitChild? row11982Orientation.signs box11982_12_gram31_run0 0 0 3 5 (-117274509511921) false = box11982_12_gram31_left := by decide +kernel

private def box11982_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram31_run0 0 0 3 5 (-117274509511921) true).map Grid.toRows)
private def box11982_12_gram31_right : Option (Grid 12) := box11982_12_gram31_rightRows.map Grid.ofRows
private theorem box11982_12_gram31_right_eq : splitChild? row11982Orientation.signs box11982_12_gram31_run0 0 0 3 5 (-117274509511921) true = box11982_12_gram31_right := by decide +kernel

private def box11982_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram31_left.bind (run row11982Orientation.signs 18 0x9321213032102197928691a4a1838273a953917281709687978693857285a875a3758753))).map Grid.toRows)
private def box11982_12_gram32_run0 : Option (Grid 12) := box11982_12_gram32_run0Rows.map Grid.ofRows
private theorem box11982_12_gram32_run0_eq : (box11982_12_gram31_left.bind (run row11982Orientation.signs 18 0x9321213032102197928691a4a1838273a953917281709687978693857285a875a3758753)) = box11982_12_gram32_run0 := by decide +kernel

private theorem box11982_12_gram32_run : box11982_12_gram31_left.bind (run row11982Orientation.signs 18 0x9321213032102197928691a4a1838273a953917281709687978693857285a875a3758753) = box11982_12_gram32_run0 :=
  box11982_12_gram32_run0_eq

def box11982_12_gram32 : Tree 12 := .close 18 0x9321213032102197928691a4a1838273a953917281709687978693857285a875a3758753
private theorem box11982_12_gram32_checked : box11982_12_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram32_run (by decide +kernel)

private def box11982_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram31_right.bind (run row11982Orientation.signs 19 0x91a4a183a963a65363729172817065b9a687968797869276978572857085a875a37593758753))).map Grid.toRows)
private def box11982_12_gram33_run0 : Option (Grid 12) := box11982_12_gram33_run0Rows.map Grid.ofRows
private theorem box11982_12_gram33_run0_eq : (box11982_12_gram31_right.bind (run row11982Orientation.signs 19 0x91a4a183a963a65363729172817065b9a687968797869276978572857085a875a37593758753)) = box11982_12_gram33_run0 := by decide +kernel

private theorem box11982_12_gram33_run : box11982_12_gram31_right.bind (run row11982Orientation.signs 19 0x91a4a183a963a65363729172817065b9a687968797869276978572857085a875a37593758753) = box11982_12_gram33_run0 :=
  box11982_12_gram33_run0_eq

def box11982_12_gram33 : Tree 12 := .close 19 0x91a4a183a963a65363729172817065b9a687968797869276978572857085a875a37593758753
private theorem box11982_12_gram33_checked : box11982_12_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram33_run (by decide +kernel)

def box11982_12_gram31 : Tree 12 := .split 1 0x8250 3 5 (-117274509511921) box11982_12_gram32 box11982_12_gram33
private theorem box11982_12_gram31_checked : box11982_12_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram31_run box11982_12_gram31_left_eq box11982_12_gram31_right_eq box11982_12_gram32_checked box11982_12_gram33_checked

private def box11982_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram30_right.bind (run row11982Orientation.signs 1 0x8250))).map Grid.toRows)
private def box11982_12_gram34_run0 : Option (Grid 12) := box11982_12_gram34_run0Rows.map Grid.ofRows
private theorem box11982_12_gram34_run0_eq : (box11982_12_gram30_right.bind (run row11982Orientation.signs 1 0x8250)) = box11982_12_gram34_run0 := by decide +kernel

private theorem box11982_12_gram34_run : box11982_12_gram30_right.bind (run row11982Orientation.signs 1 0x8250) = box11982_12_gram34_run0 :=
  box11982_12_gram34_run0_eq

private def box11982_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram34_run0 0 0 3 5 (-117274509511921) false).map Grid.toRows)
private def box11982_12_gram34_left : Option (Grid 12) := box11982_12_gram34_leftRows.map Grid.ofRows
private theorem box11982_12_gram34_left_eq : splitChild? row11982Orientation.signs box11982_12_gram34_run0 0 0 3 5 (-117274509511921) false = box11982_12_gram34_left := by decide +kernel

private def box11982_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_12_gram34_run0 0 0 3 5 (-117274509511921) true).map Grid.toRows)
private def box11982_12_gram34_right : Option (Grid 12) := box11982_12_gram34_rightRows.map Grid.ofRows
private theorem box11982_12_gram34_right_eq : splitChild? row11982Orientation.signs box11982_12_gram34_run0 0 0 3 5 (-117274509511921) true = box11982_12_gram34_right := by decide +kernel

private def box11982_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram34_left.bind (run row11982Orientation.signs 32 0xa194a183a9729172a94192318170a25097869286827693857285a875a375a07591a4a194a1837083827380738163a9538753a253a05370539172613221505130))).map Grid.toRows)
private def box11982_12_gram35_run0 : Option (Grid 12) := box11982_12_gram35_run0Rows.map Grid.ofRows
private theorem box11982_12_gram35_run0_eq : (box11982_12_gram34_left.bind (run row11982Orientation.signs 32 0xa194a183a9729172a94192318170a25097869286827693857285a875a375a07591a4a194a1837083827380738163a9538753a253a05370539172613221505130)) = box11982_12_gram35_run0 := by decide +kernel

private theorem box11982_12_gram35_run : box11982_12_gram34_left.bind (run row11982Orientation.signs 32 0xa194a183a9729172a94192318170a25097869286827693857285a875a375a07591a4a194a1837083827380738163a9538753a253a05370539172613221505130) = box11982_12_gram35_run0 :=
  box11982_12_gram35_run0_eq

def box11982_12_gram35 : Tree 12 := .close 32 0xa194a183a9729172a94192318170a25097869286827693857285a875a375a07591a4a194a1837083827380738163a9538753a253a05370539172613221505130
private theorem box11982_12_gram35_checked : box11982_12_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box11982_12_gram35_run (by decide +kernel)

private def box11982_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram34_right.bind (run row11982Orientation.signs 14 0xa194a983a183917281707285a875a375937593659783657387537053))).map Grid.toRows)
private def box11982_12_gram36_run0 : Option (Grid 12) := box11982_12_gram36_run0Rows.map Grid.ofRows
private theorem box11982_12_gram36_run0_eq : (box11982_12_gram34_right.bind (run row11982Orientation.signs 14 0xa194a983a183917281707285a875a375937593659783657387537053)) = box11982_12_gram36_run0 := by decide +kernel

private theorem box11982_12_gram36_run : box11982_12_gram34_right.bind (run row11982Orientation.signs 14 0xa194a983a183917281707285a875a375937593659783657387537053) = box11982_12_gram36_run0 :=
  box11982_12_gram36_run0_eq

def box11982_12_gram36 : Tree 12 := .close 14 0xa194a983a183917281707285a875a375937593659783657387537053
private theorem box11982_12_gram36_checked : box11982_12_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram36_run (by decide +kernel)

def box11982_12_gram34 : Tree 12 := .split 1 0x8250 3 5 (-117274509511921) box11982_12_gram35 box11982_12_gram36
private theorem box11982_12_gram34_checked : box11982_12_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram34_run box11982_12_gram34_left_eq box11982_12_gram34_right_eq box11982_12_gram35_checked box11982_12_gram36_checked

def box11982_12_gram30 : Tree 12 := .split 7 0x9687978682769385a875a3758753 0 5 (81635204772254) box11982_12_gram31 box11982_12_gram34
private theorem box11982_12_gram30_checked : box11982_12_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram30_run box11982_12_gram30_left_eq box11982_12_gram30_right_eq box11982_12_gram31_checked box11982_12_gram34_checked

private def box11982_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram29_right.bind (run row11982Orientation.signs 10 0x7386639576859375936565836573875396536532))).map Grid.toRows)
private def box11982_12_gram37_run0 : Option (Grid 12) := box11982_12_gram37_run0Rows.map Grid.ofRows
private theorem box11982_12_gram37_run0_eq : (box11982_12_gram29_right.bind (run row11982Orientation.signs 10 0x7386639576859375936565836573875396536532)) = box11982_12_gram37_run0 := by decide +kernel

private theorem box11982_12_gram37_run : box11982_12_gram29_right.bind (run row11982Orientation.signs 10 0x7386639576859375936565836573875396536532) = box11982_12_gram37_run0 :=
  box11982_12_gram37_run0_eq

def box11982_12_gram37 : Tree 12 := .close 10 0x7386639576859375936565836573875396536532
private theorem box11982_12_gram37_checked : box11982_12_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram37_run (by decide +kernel)

def box11982_12_gram29 : Tree 12 := .split 0 0x0 3 5 (-99109475118671) box11982_12_gram30 box11982_12_gram37
private theorem box11982_12_gram29_checked : box11982_12_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram29_run box11982_12_gram29_left_eq box11982_12_gram29_right_eq box11982_12_gram30_checked box11982_12_gram37_checked

def box11982_12_gram21 : Tree 12 := .split 4 0x92b6968793758753 0 5 (63286190342989) box11982_12_gram22 box11982_12_gram29
private theorem box11982_12_gram21_checked : box11982_12_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_12_gram21_run box11982_12_gram21_left_eq box11982_12_gram21_right_eq box11982_12_gram22_checked box11982_12_gram29_checked

def box11982_12_gram1 : Tree 12 := .split 0 0x0 3 5 (-135439543905171) box11982_12_gram2 box11982_12_gram21
private theorem box11982_12_gram1_checked : box11982_12_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_12_gram1_run box11982_12_gram1_left_eq box11982_12_gram1_right_eq box11982_12_gram2_checked box11982_12_gram21_checked

private def box11982_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram0_right.bind (run row11982Orientation.signs 32 0x90319380937091709750971050977095718390529231903197809380917081702170975092b69086709591729052968792b6978696b590859375907550626052658087505320))).map Grid.toRows)
private def box11982_12_gram38_run0 : Option (Grid 12) := box11982_12_gram38_run0Rows.map Grid.ofRows
private theorem box11982_12_gram38_run0_eq : (box11982_12_gram0_right.bind (run row11982Orientation.signs 32 0x90319380937091709750971050977095718390529231903197809380917081702170975092b69086709591729052968792b6978696b590859375907550626052658087505320)) = box11982_12_gram38_run0 := by decide +kernel

private def box11982_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_12_gram38_run0.bind (run row11982Orientation.signs 3 0x903193809370))).map Grid.toRows)
private def box11982_12_gram38_run32 : Option (Grid 12) := box11982_12_gram38_run32Rows.map Grid.ofRows
private theorem box11982_12_gram38_run32_eq : (box11982_12_gram38_run0.bind (run row11982Orientation.signs 3 0x903193809370)) = box11982_12_gram38_run32 := by decide +kernel

private theorem box11982_12_gram38_run : box11982_12_gram0_right.bind (run row11982Orientation.signs 35 0x90319380937091709750971050977095718390529231903197809380917081702170975092b69086709591729052968792b6978696b590859375907550626052658087505320) = box11982_12_gram38_run32 :=
  run_from_eq row11982Orientation.signs 32 3 0x90319380937091709750971050977095718390529231903197809380917081702170975092b69086709591729052968792b6978696b590859375907550626052658087505320 box11982_12_gram38_run0_eq (box11982_12_gram38_run32_eq)

def box11982_12_gram38 : Tree 12 := .close 35 0x90319380937091709750971050977095718390529231903197809380917081702170975092b69086709591729052968792b6978696b590859375907550626052658087505320
private theorem box11982_12_gram38_checked : box11982_12_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_12_gram38_run (by decide +kernel)

def box11982_12_gram0 : Tree 12 := .split 43 0xb263b372607292b5b2637063b3726072b26381637063b372607276326132703260326170213053b7b376b2763276a2758763b26372637063b3726372607276327032603240313276b4956173b2637263706376323270 0 5 (99984219201520) box11982_12_gram1 box11982_12_gram38
private theorem box11982_12_gram0_checked : box11982_12_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_12_start = true :=
  Tree.checkToFrom_split_eq box11982_12_gram0_run box11982_12_gram0_left_eq box11982_12_gram0_right_eq box11982_12_gram1_checked box11982_12_gram38_checked

def box11982_12 : CoherenceTree 12 := .box box11982_12_gram0

theorem box11982_12_checked : box11982_12.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11982_12_gram0)
    box11982_12_start_eq box11982_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
