module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

/-! # Gram checks for row 27704 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram2_left.bind (run row27704Orientation.signs 1 0xb083))).map Grid.toRows)
private def box27704_13_gram3_run0 : Option (Grid 12) := box27704_13_gram3_run0Rows.map Grid.ofRows
private theorem box27704_13_gram3_run0_eq : (box27704_13_gram2_left.bind (run row27704Orientation.signs 1 0xb083)) = box27704_13_gram3_run0 := by decide +kernel

private theorem box27704_13_gram3_run : box27704_13_gram2_left.bind (run row27704Orientation.signs 1 0xb083) = box27704_13_gram3_run0 :=
  box27704_13_gram3_run0_eq

private def box27704_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram3_run0 0 0 2 3 (59646916486862) false).map Grid.toRows)
private def box27704_13_gram3_left : Option (Grid 12) := box27704_13_gram3_leftRows.map Grid.ofRows
private theorem box27704_13_gram3_left_eq : splitChild? row27704Orientation.signs box27704_13_gram3_run0 0 0 2 3 (59646916486862) false = box27704_13_gram3_left := by decide +kernel

private def box27704_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram3_run0 0 0 2 3 (59646916486862) true).map Grid.toRows)
private def box27704_13_gram3_right : Option (Grid 12) := box27704_13_gram3_rightRows.map Grid.ofRows
private theorem box27704_13_gram3_right_eq : splitChild? row27704Orientation.signs box27704_13_gram3_run0 0 0 2 3 (59646916486862) true = box27704_13_gram3_right := by decide +kernel

private def box27704_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram3_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b132a28782b6b26382302130))).map Grid.toRows)
private def box27704_13_gram4_run0 : Option (Grid 12) := box27704_13_gram4_run0Rows.map Grid.ofRows
private theorem box27704_13_gram4_run0_eq : (box27704_13_gram3_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b132a28782b6b26382302130)) = box27704_13_gram4_run0 := by decide +kernel

private theorem box27704_13_gram4_run : box27704_13_gram3_left.bind (run row27704Orientation.signs 8 0xa1b5ba81b132a28782b6b26382302130) = box27704_13_gram4_run0 :=
  box27704_13_gram4_run0_eq

private def box27704_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram4_run0 0 0 0 8 (53843290103756) false).map Grid.toRows)
private def box27704_13_gram4_left : Option (Grid 12) := box27704_13_gram4_leftRows.map Grid.ofRows
private theorem box27704_13_gram4_left_eq : splitChild? row27704Orientation.signs box27704_13_gram4_run0 0 0 0 8 (53843290103756) false = box27704_13_gram4_left := by decide +kernel

private def box27704_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram4_run0 0 0 0 8 (53843290103756) true).map Grid.toRows)
private def box27704_13_gram4_right : Option (Grid 12) := box27704_13_gram4_rightRows.map Grid.ofRows
private theorem box27704_13_gram4_right_eq : splitChild? row27704Orientation.signs box27704_13_gram4_run0 0 0 0 8 (53843290103756) true = box27704_13_gram4_right := by decide +kernel

private def box27704_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram4_left.bind (run row27704Orientation.signs 21 0x4081543184904380b098b481a08140818490a287a1b56193908361b2a382b13240818721918021808230))).map Grid.toRows)
private def box27704_13_gram5_run0 : Option (Grid 12) := box27704_13_gram5_run0Rows.map Grid.ofRows
private theorem box27704_13_gram5_run0_eq : (box27704_13_gram4_left.bind (run row27704Orientation.signs 21 0x4081543184904380b098b481a08140818490a287a1b56193908361b2a382b13240818721918021808230)) = box27704_13_gram5_run0 := by decide +kernel

private theorem box27704_13_gram5_run : box27704_13_gram4_left.bind (run row27704Orientation.signs 21 0x4081543184904380b098b481a08140818490a287a1b56193908361b2a382b13240818721918021808230) = box27704_13_gram5_run0 :=
  box27704_13_gram5_run0_eq

private def box27704_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram5_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box27704_13_gram5_left : Option (Grid 12) := box27704_13_gram5_leftRows.map Grid.ofRows
private theorem box27704_13_gram5_left_eq : splitChild? row27704Orientation.signs box27704_13_gram5_run0 0 0 2 3 (43664604294595) false = box27704_13_gram5_left := by decide +kernel

private def box27704_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram5_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box27704_13_gram5_right : Option (Grid 12) := box27704_13_gram5_rightRows.map Grid.ofRows
private theorem box27704_13_gram5_right_eq : splitChild? row27704Orientation.signs box27704_13_gram5_run0 0 0 2 3 (43664604294595) true = box27704_13_gram5_right := by decide +kernel

private def box27704_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram5_left.bind (run row27704Orientation.signs 32 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0b480a4802180b120a2b892b8b098a28782b6a1b5b98471849283b26360b2b482a38273827182a082ba32b132b0326032a281b45142318721a321428082302130))).map Grid.toRows)
private def box27704_13_gram6_run0 : Option (Grid 12) := box27704_13_gram6_run0Rows.map Grid.ofRows
private theorem box27704_13_gram6_run0_eq : (box27704_13_gram5_left.bind (run row27704Orientation.signs 32 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0b480a4802180b120a2b892b8b098a28782b6a1b5b98471849283b26360b2b482a38273827182a082ba32b132b0326032a281b45142318721a321428082302130)) = box27704_13_gram6_run0 := by decide +kernel

private def box27704_13_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram6_run0.bind (run row27704Orientation.signs 32 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0))).map Grid.toRows)
private def box27704_13_gram6_run32 : Option (Grid 12) := box27704_13_gram6_run32Rows.map Grid.ofRows
private theorem box27704_13_gram6_run32_eq : (box27704_13_gram6_run0.bind (run row27704Orientation.signs 32 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0)) = box27704_13_gram6_run32 := by decide +kernel

private def box27704_13_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram6_run32.bind (run row27704Orientation.signs 1 0xb473))).map Grid.toRows)
private def box27704_13_gram6_run64 : Option (Grid 12) := box27704_13_gram6_run64Rows.map Grid.ofRows
private theorem box27704_13_gram6_run64_eq : (box27704_13_gram6_run32.bind (run row27704Orientation.signs 1 0xb473)) = box27704_13_gram6_run64 := by decide +kernel

private theorem box27704_13_gram6_run : box27704_13_gram5_left.bind (run row27704Orientation.signs 65 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0b480a4802180b120a2b892b8b098a28782b6a1b5b98471849283b26360b2b482a38273827182a082ba32b132b0326032a281b45142318721a321428082302130) = box27704_13_gram6_run64 :=
  run_from_eq row27704Orientation.signs 32 33 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0b480a4802180b120a2b892b8b098a28782b6a1b5b98471849283b26360b2b482a38273827182a082ba32b132b0326032a281b45142318721a321428082302130 box27704_13_gram6_run0_eq (run_from_eq row27704Orientation.signs 32 1 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0 box27704_13_gram6_run32_eq (box27704_13_gram6_run64_eq))

def box27704_13_gram6 : Tree 12 := .close 65 0xb473b74343b2b7a2b3a273a2ba82b482b732a271b451a321732154b02180a2b8b7a8a2878296a1b5b1a5718492838642ba32b132b03250b187a154a1a32164b042b0b480a4802180b120a2b892b8b098a28782b6a1b5b98471849283b26360b2b482a38273827182a082ba32b132b0326032a281b45142318721a321428082302130
private theorem box27704_13_gram6_checked : box27704_13_gram6.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram6_run (by decide +kernel)

private def box27704_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram5_right.bind (run row27704Orientation.signs 31 0xb482b45154b042808240b42042a78296b0849283b482863250b14081b451a4804280a2b882968193b2639162ba32b1326132b032a03292318621a3212130))).map Grid.toRows)
private def box27704_13_gram7_run0 : Option (Grid 12) := box27704_13_gram7_run0Rows.map Grid.ofRows
private theorem box27704_13_gram7_run0_eq : (box27704_13_gram5_right.bind (run row27704Orientation.signs 31 0xb482b45154b042808240b42042a78296b0849283b482863250b14081b451a4804280a2b882968193b2639162ba32b1326132b032a03292318621a3212130)) = box27704_13_gram7_run0 := by decide +kernel

private theorem box27704_13_gram7_run : box27704_13_gram5_right.bind (run row27704Orientation.signs 31 0xb482b45154b042808240b42042a78296b0849283b482863250b14081b451a4804280a2b882968193b2639162ba32b1326132b032a03292318621a3212130) = box27704_13_gram7_run0 :=
  box27704_13_gram7_run0_eq

def box27704_13_gram7 : Tree 12 := .close 31 0xb482b45154b042808240b42042a78296b0849283b482863250b14081b451a4804280a2b882968193b2639162ba32b1326132b032a03292318621a3212130
private theorem box27704_13_gram7_checked : box27704_13_gram7.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram7_run (by decide +kernel)

def box27704_13_gram5 : Tree 12 := .split 21 0x4081543184904380b098b481a08140818490a287a1b56193908361b2a382b13240818721918021808230 2 3 (43664604294595) box27704_13_gram6 box27704_13_gram7
private theorem box27704_13_gram5_checked : box27704_13_gram5.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram5_run box27704_13_gram5_left_eq box27704_13_gram5_right_eq box27704_13_gram6_checked box27704_13_gram7_checked

private def box27704_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram4_right.bind (run row27704Orientation.signs 12 0x84904380b4814081849040818490b0989083a08140818130))).map Grid.toRows)
private def box27704_13_gram8_run0 : Option (Grid 12) := box27704_13_gram8_run0Rows.map Grid.ofRows
private theorem box27704_13_gram8_run0_eq : (box27704_13_gram4_right.bind (run row27704Orientation.signs 12 0x84904380b4814081849040818490b0989083a08140818130)) = box27704_13_gram8_run0 := by decide +kernel

private theorem box27704_13_gram8_run : box27704_13_gram4_right.bind (run row27704Orientation.signs 12 0x84904380b4814081849040818490b0989083a08140818130) = box27704_13_gram8_run0 :=
  box27704_13_gram8_run0_eq

private def box27704_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram8_run0 0 0 2 3 (43664604294595) false).map Grid.toRows)
private def box27704_13_gram8_left : Option (Grid 12) := box27704_13_gram8_leftRows.map Grid.ofRows
private theorem box27704_13_gram8_left_eq : splitChild? row27704Orientation.signs box27704_13_gram8_run0 0 0 2 3 (43664604294595) false = box27704_13_gram8_left := by decide +kernel

private def box27704_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram8_run0 0 0 2 3 (43664604294595) true).map Grid.toRows)
private def box27704_13_gram8_right : Option (Grid 12) := box27704_13_gram8_rightRows.map Grid.ofRows
private theorem box27704_13_gram8_right_eq : splitChild? row27704Orientation.signs box27704_13_gram8_run0 0 0 2 3 (43664604294595) true = box27704_13_gram8_right := by decide +kernel

private def box27704_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram8_left.bind (run row27704Orientation.signs 32 0x528485b254b2b482853254325281b451854154b042b0b48082b5b08452b35281b451854152b0b0a850b154a1a481a081a1b5b132b032ba90b980b940b263b482b032a0324281423182302130))).map Grid.toRows)
private def box27704_13_gram9_run0 : Option (Grid 12) := box27704_13_gram9_run0Rows.map Grid.ofRows
private theorem box27704_13_gram9_run0_eq : (box27704_13_gram8_left.bind (run row27704Orientation.signs 32 0x528485b254b2b482853254325281b451854154b042b0b48082b5b08452b35281b451854152b0b0a850b154a1a481a081a1b5b132b032ba90b980b940b263b482b032a0324281423182302130)) = box27704_13_gram9_run0 := by decide +kernel

private def box27704_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram9_run0.bind (run row27704Orientation.signs 6 0x528485b254b2b48285325432))).map Grid.toRows)
private def box27704_13_gram9_run32 : Option (Grid 12) := box27704_13_gram9_run32Rows.map Grid.ofRows
private theorem box27704_13_gram9_run32_eq : (box27704_13_gram9_run0.bind (run row27704Orientation.signs 6 0x528485b254b2b48285325432)) = box27704_13_gram9_run32 := by decide +kernel

private theorem box27704_13_gram9_run : box27704_13_gram8_left.bind (run row27704Orientation.signs 38 0x528485b254b2b482853254325281b451854154b042b0b48082b5b08452b35281b451854152b0b0a850b154a1a481a081a1b5b132b032ba90b980b940b263b482b032a0324281423182302130) = box27704_13_gram9_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0x528485b254b2b482853254325281b451854154b042b0b48082b5b08452b35281b451854152b0b0a850b154a1a481a081a1b5b132b032ba90b980b940b263b482b032a0324281423182302130 box27704_13_gram9_run0_eq (box27704_13_gram9_run32_eq)

def box27704_13_gram9 : Tree 12 := .close 38 0x528485b254b2b482853254325281b451854154b042b0b48082b5b08452b35281b451854152b0b0a850b154a1a481a081a1b5b132b032ba90b980b940b263b482b032a0324281423182302130
private theorem box27704_13_gram9_checked : box27704_13_gram9.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram9_run (by decide +kernel)

private def box27704_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram8_right.bind (run row27704Orientation.signs 32 0xb05454b3b4825082b042b0324281b4518541b2408240b42054b842a782b4b08452b3b48252a1a481b4518541a2b842a7a1b554a1a481ba21a2b8a1b5b132b032ba21a287a1b5b263ba32b1328721a321428082302130))).map Grid.toRows)
private def box27704_13_gram10_run0 : Option (Grid 12) := box27704_13_gram10_run0Rows.map Grid.ofRows
private theorem box27704_13_gram10_run0_eq : (box27704_13_gram8_right.bind (run row27704Orientation.signs 32 0xb05454b3b4825082b042b0324281b4518541b2408240b42054b842a782b4b08452b3b48252a1a481b4518541a2b842a7a1b554a1a481ba21a2b8a1b5b132b032ba21a287a1b5b263ba32b1328721a321428082302130)) = box27704_13_gram10_run0 := by decide +kernel

private def box27704_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram10_run0.bind (run row27704Orientation.signs 11 0xb05454b3b4825082b042b0324281b4518541b2408240))).map Grid.toRows)
private def box27704_13_gram10_run32 : Option (Grid 12) := box27704_13_gram10_run32Rows.map Grid.ofRows
private theorem box27704_13_gram10_run32_eq : (box27704_13_gram10_run0.bind (run row27704Orientation.signs 11 0xb05454b3b4825082b042b0324281b4518541b2408240)) = box27704_13_gram10_run32 := by decide +kernel

private theorem box27704_13_gram10_run : box27704_13_gram8_right.bind (run row27704Orientation.signs 43 0xb05454b3b4825082b042b0324281b4518541b2408240b42054b842a782b4b08452b3b48252a1a481b4518541a2b842a7a1b554a1a481ba21a2b8a1b5b132b032ba21a287a1b5b263ba32b1328721a321428082302130) = box27704_13_gram10_run32 :=
  run_from_eq row27704Orientation.signs 32 11 0xb05454b3b4825082b042b0324281b4518541b2408240b42054b842a782b4b08452b3b48252a1a481b4518541a2b842a7a1b554a1a481ba21a2b8a1b5b132b032ba21a287a1b5b263ba32b1328721a321428082302130 box27704_13_gram10_run0_eq (box27704_13_gram10_run32_eq)

def box27704_13_gram10 : Tree 12 := .close 43 0xb05454b3b4825082b042b0324281b4518541b2408240b42054b842a782b4b08452b3b48252a1a481b4518541a2b842a7a1b554a1a481ba21a2b8a1b5b132b032ba21a287a1b5b263ba32b1328721a321428082302130
private theorem box27704_13_gram10_checked : box27704_13_gram10.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram10_run (by decide +kernel)

def box27704_13_gram8 : Tree 12 := .split 12 0x84904380b4814081849040818490b0989083a08140818130 2 3 (43664604294595) box27704_13_gram9 box27704_13_gram10
private theorem box27704_13_gram8_checked : box27704_13_gram8.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram8_run box27704_13_gram8_left_eq box27704_13_gram8_right_eq box27704_13_gram9_checked box27704_13_gram10_checked

def box27704_13_gram4 : Tree 12 := .split 8 0xa1b5ba81b132a28782b6b26382302130 0 8 (53843290103756) box27704_13_gram5 box27704_13_gram8
private theorem box27704_13_gram4_checked : box27704_13_gram4.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram4_run box27704_13_gram4_left_eq box27704_13_gram4_right_eq box27704_13_gram5_checked box27704_13_gram8_checked

private def box27704_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram3_right.bind (run row27704Orientation.signs 1 0x2130))).map Grid.toRows)
private def box27704_13_gram11_run0 : Option (Grid 12) := box27704_13_gram11_run0Rows.map Grid.ofRows
private theorem box27704_13_gram11_run0_eq : (box27704_13_gram3_right.bind (run row27704Orientation.signs 1 0x2130)) = box27704_13_gram11_run0 := by decide +kernel

private theorem box27704_13_gram11_run : box27704_13_gram3_right.bind (run row27704Orientation.signs 1 0x2130) = box27704_13_gram11_run0 :=
  box27704_13_gram11_run0_eq

private def box27704_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram11_run0 0 0 0 8 (53843290103756) false).map Grid.toRows)
private def box27704_13_gram11_left : Option (Grid 12) := box27704_13_gram11_leftRows.map Grid.ofRows
private theorem box27704_13_gram11_left_eq : splitChild? row27704Orientation.signs box27704_13_gram11_run0 0 0 0 8 (53843290103756) false = box27704_13_gram11_left := by decide +kernel

private def box27704_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram11_run0 0 0 0 8 (53843290103756) true).map Grid.toRows)
private def box27704_13_gram11_right : Option (Grid 12) := box27704_13_gram11_rightRows.map Grid.ofRows
private theorem box27704_13_gram11_right_eq : splitChild? row27704Orientation.signs box27704_13_gram11_run0 0 0 0 8 (53843290103756) true = box27704_13_gram11_right := by decide +kernel

private def box27704_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram11_left.bind (run row27704Orientation.signs 9 0x4380408184904081b2969083923184909180))).map Grid.toRows)
private def box27704_13_gram12_run0 : Option (Grid 12) := box27704_13_gram12_run0Rows.map Grid.ofRows
private theorem box27704_13_gram12_run0_eq : (box27704_13_gram11_left.bind (run row27704Orientation.signs 9 0x4380408184904081b2969083923184909180)) = box27704_13_gram12_run0 := by decide +kernel

private theorem box27704_13_gram12_run : box27704_13_gram11_left.bind (run row27704Orientation.signs 9 0x4380408184904081b2969083923184909180) = box27704_13_gram12_run0 :=
  box27704_13_gram12_run0_eq

private def box27704_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram12_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box27704_13_gram12_left : Option (Grid 12) := box27704_13_gram12_leftRows.map Grid.ofRows
private theorem box27704_13_gram12_left_eq : splitChild? row27704Orientation.signs box27704_13_gram12_run0 0 0 2 3 (75629228679129) false = box27704_13_gram12_left := by decide +kernel

private def box27704_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram12_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box27704_13_gram12_right : Option (Grid 12) := box27704_13_gram12_rightRows.map Grid.ofRows
private theorem box27704_13_gram12_right_eq : splitChild? row27704Orientation.signs box27704_13_gram12_run0 0 0 2 3 (75629228679129) true = box27704_13_gram12_right := by decide +kernel

private def box27704_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram12_left.bind (run row27704Orientation.signs 32 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b59283a032a081ba21a321a480a2b88296a1b59283a082a081ba2186218296a1b56132ba218621a1b561b2ba32b132a321a287b263a38261329231872182302130))).map Grid.toRows)
private def box27704_13_gram13_run0 : Option (Grid 12) := box27704_13_gram13_run0Rows.map Grid.ofRows
private theorem box27704_13_gram13_run0_eq : (box27704_13_gram12_left.bind (run row27704Orientation.signs 32 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b59283a032a081ba21a321a480a2b88296a1b59283a082a081ba2186218296a1b56132ba218621a1b561b2ba32b132a321a287b263a38261329231872182302130)) = box27704_13_gram13_run0 := by decide +kernel

private def box27704_13_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram13_run0.bind (run row27704Orientation.signs 17 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b5))).map Grid.toRows)
private def box27704_13_gram13_run32 : Option (Grid 12) := box27704_13_gram13_run32Rows.map Grid.ofRows
private theorem box27704_13_gram13_run32_eq : (box27704_13_gram13_run0.bind (run row27704Orientation.signs 17 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b5)) = box27704_13_gram13_run32 := by decide +kernel

private theorem box27704_13_gram13_run : box27704_13_gram12_left.bind (run row27704Orientation.signs 49 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b59283a032a081ba21a321a480a2b88296a1b59283a082a081ba2186218296a1b56132ba218621a1b561b2ba32b132a321a287b263a38261329231872182302130) = box27704_13_gram13_run32 :=
  run_from_eq row27704Orientation.signs 32 17 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b59283a032a081ba21a321a480a2b88296a1b59283a082a081ba2186218296a1b56132ba218621a1b561b2ba32b132a321a287b263a38261329231872182302130 box27704_13_gram13_run0_eq (box27704_13_gram13_run32_eq)

def box27704_13_gram13 : Tree 12 := .close 49 0xb253524353425432432152a742a7a27452b3a47252a14281a480a2b842a78296a1b59283a032a081ba21a321a480a2b88296a1b59283a082a081ba2186218296a1b56132ba218621a1b561b2ba32b132a321a287b263a38261329231872182302130
private theorem box27704_13_gram13_checked : box27704_13_gram13.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram13_run (by decide +kernel)

private def box27704_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram12_right.bind (run row27704Orientation.signs 7 0x61b2b132b263b296613292312130))).map Grid.toRows)
private def box27704_13_gram14_run0 : Option (Grid 12) := box27704_13_gram14_run0Rows.map Grid.ofRows
private theorem box27704_13_gram14_run0_eq : (box27704_13_gram12_right.bind (run row27704Orientation.signs 7 0x61b2b132b263b296613292312130)) = box27704_13_gram14_run0 := by decide +kernel

private theorem box27704_13_gram14_run : box27704_13_gram12_right.bind (run row27704Orientation.signs 7 0x61b2b132b263b296613292312130) = box27704_13_gram14_run0 :=
  box27704_13_gram14_run0_eq

private def box27704_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram14_run0 0 0 0 8 (42763526122912) false).map Grid.toRows)
private def box27704_13_gram14_left : Option (Grid 12) := box27704_13_gram14_leftRows.map Grid.ofRows
private theorem box27704_13_gram14_left_eq : splitChild? row27704Orientation.signs box27704_13_gram14_run0 0 0 0 8 (42763526122912) false = box27704_13_gram14_left := by decide +kernel

private def box27704_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram14_run0 0 0 0 8 (42763526122912) true).map Grid.toRows)
private def box27704_13_gram14_right : Option (Grid 12) := box27704_13_gram14_rightRows.map Grid.ofRows
private theorem box27704_13_gram14_right_eq : splitChild? row27704Orientation.signs box27704_13_gram14_run0 0 0 0 8 (42763526122912) true = box27704_13_gram14_right := by decide +kernel

private def box27704_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram14_left.bind (run row27704Orientation.signs 32 0x42a7a261a480a6b8a16565b3a0824281ba21a6218621a6b865b8a2b88296a1b5a2746132ba8142818541543192318490a4804380862061206098b193619391839083b182a082a0814081862182308130))).map Grid.toRows)
private def box27704_13_gram15_run0 : Option (Grid 12) := box27704_13_gram15_run0Rows.map Grid.ofRows
private theorem box27704_13_gram15_run0_eq : (box27704_13_gram14_left.bind (run row27704Orientation.signs 32 0x42a7a261a480a6b8a16565b3a0824281ba21a6218621a6b865b8a2b88296a1b5a2746132ba8142818541543192318490a4804380862061206098b193619391839083b182a082a0814081862182308130)) = box27704_13_gram15_run0 := by decide +kernel

private def box27704_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram15_run0.bind (run row27704Orientation.signs 8 0x42a7a261a480a6b8a16565b3a0824281))).map Grid.toRows)
private def box27704_13_gram15_run32 : Option (Grid 12) := box27704_13_gram15_run32Rows.map Grid.ofRows
private theorem box27704_13_gram15_run32_eq : (box27704_13_gram15_run0.bind (run row27704Orientation.signs 8 0x42a7a261a480a6b8a16565b3a0824281)) = box27704_13_gram15_run32 := by decide +kernel

private theorem box27704_13_gram15_run : box27704_13_gram14_left.bind (run row27704Orientation.signs 40 0x42a7a261a480a6b8a16565b3a0824281ba21a6218621a6b865b8a2b88296a1b5a2746132ba8142818541543192318490a4804380862061206098b193619391839083b182a082a0814081862182308130) = box27704_13_gram15_run32 :=
  run_from_eq row27704Orientation.signs 32 8 0x42a7a261a480a6b8a16565b3a0824281ba21a6218621a6b865b8a2b88296a1b5a2746132ba8142818541543192318490a4804380862061206098b193619391839083b182a082a0814081862182308130 box27704_13_gram15_run0_eq (box27704_13_gram15_run32_eq)

def box27704_13_gram15 : Tree 12 := .close 40 0x42a7a261a480a6b8a16565b3a0824281ba21a6218621a6b865b8a2b88296a1b5a2746132ba8142818541543192318490a4804380862061206098b193619391839083b182a082a0814081862182308130
private theorem box27704_13_gram15_checked : box27704_13_gram15.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram15_run (by decide +kernel)

private def box27704_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram14_right.bind (run row27704Orientation.signs 32 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8a2b8a1b5a2748193a0826132ba814281a0814081854154318490a48043809180862061206098a287a1b59083b182a0828632ba81a08140818621849082308130))).map Grid.toRows)
private def box27704_13_gram16_run0 : Option (Grid 12) := box27704_13_gram16_run0Rows.map Grid.ofRows
private theorem box27704_13_gram16_run0_eq : (box27704_13_gram14_right.bind (run row27704Orientation.signs 32 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8a2b8a1b5a2748193a0826132ba814281a0814081854154318490a48043809180862061206098a287a1b59083b182a0828632ba81a08140818621849082308130)) = box27704_13_gram16_run0 := by decide +kernel

private def box27704_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram16_run0.bind (run row27704Orientation.signs 26 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8))).map Grid.toRows)
private def box27704_13_gram16_run32 : Option (Grid 12) := box27704_13_gram16_run32Rows.map Grid.ofRows
private theorem box27704_13_gram16_run32_eq : (box27704_13_gram16_run0.bind (run row27704Orientation.signs 26 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8)) = box27704_13_gram16_run32 := by decide +kernel

private theorem box27704_13_gram16_run : box27704_13_gram14_right.bind (run row27704Orientation.signs 58 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8a2b8a1b5a2748193a0826132ba814281a0814081854154318490a48043809180862061206098a287a1b59083b182a0828632ba81a08140818621849082308130) = box27704_13_gram16_run32 :=
  run_from_eq row27704Orientation.signs 32 26 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8a2b8a1b5a2748193a0826132ba814281a0814081854154318490a48043809180862061206098a287a1b59083b182a0828632ba81a08140818621849082308130 box27704_13_gram16_run0_eq (box27704_13_gram16_run32_eq)

def box27704_13_gram16 : Tree 12 := .close 58 0xa274a472a281a48042a7a165a274a083a082a472a621a321a480a6b8a2b8a1b5a27465b3a08242814081ba2186218490a48065b8a2b8a1b5a2748193a0826132ba814281a0814081854154318490a48043809180862061206098a287a1b59083b182a0828632ba81a08140818621849082308130
private theorem box27704_13_gram16_checked : box27704_13_gram16.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram16_run (by decide +kernel)

def box27704_13_gram14 : Tree 12 := .split 7 0x61b2b132b263b296613292312130 0 8 (42763526122912) box27704_13_gram15 box27704_13_gram16
private theorem box27704_13_gram14_checked : box27704_13_gram14.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram14_run box27704_13_gram14_left_eq box27704_13_gram14_right_eq box27704_13_gram15_checked box27704_13_gram16_checked

def box27704_13_gram12 : Tree 12 := .split 9 0x4380408184904081b2969083923184909180 2 3 (75629228679129) box27704_13_gram13 box27704_13_gram14
private theorem box27704_13_gram12_checked : box27704_13_gram12.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram12_run box27704_13_gram12_left_eq box27704_13_gram12_right_eq box27704_13_gram13_checked box27704_13_gram14_checked

private def box27704_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram11_right.bind (run row27704Orientation.signs 12 0x4081849040818490b2964081923184909180908340818130))).map Grid.toRows)
private def box27704_13_gram17_run0 : Option (Grid 12) := box27704_13_gram17_run0Rows.map Grid.ofRows
private theorem box27704_13_gram17_run0_eq : (box27704_13_gram11_right.bind (run row27704Orientation.signs 12 0x4081849040818490b2964081923184909180908340818130)) = box27704_13_gram17_run0 := by decide +kernel

private theorem box27704_13_gram17_run : box27704_13_gram11_right.bind (run row27704Orientation.signs 12 0x4081849040818490b2964081923184909180908340818130) = box27704_13_gram17_run0 :=
  box27704_13_gram17_run0_eq

private def box27704_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram17_run0 0 0 2 3 (75629228679129) false).map Grid.toRows)
private def box27704_13_gram17_left : Option (Grid 12) := box27704_13_gram17_leftRows.map Grid.ofRows
private theorem box27704_13_gram17_left_eq : splitChild? row27704Orientation.signs box27704_13_gram17_run0 0 0 2 3 (75629228679129) false = box27704_13_gram17_left := by decide +kernel

private def box27704_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram17_run0 0 0 2 3 (75629228679129) true).map Grid.toRows)
private def box27704_13_gram17_right : Option (Grid 12) := box27704_13_gram17_rightRows.map Grid.ofRows
private theorem box27704_13_gram17_right_eq : splitChild? row27704Orientation.signs box27704_13_gram17_run0 0 0 2 3 (75629228679129) true = box27704_13_gram17_right := by decide +kernel

private def box27704_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram17_left.bind (run row27704Orientation.signs 8 0xa1b5ba81a081a082b132b26382302130))).map Grid.toRows)
private def box27704_13_gram18_run0 : Option (Grid 12) := box27704_13_gram18_run0Rows.map Grid.ofRows
private theorem box27704_13_gram18_run0_eq : (box27704_13_gram17_left.bind (run row27704Orientation.signs 8 0xa1b5ba81a081a082b132b26382302130)) = box27704_13_gram18_run0 := by decide +kernel

private theorem box27704_13_gram18_run : box27704_13_gram17_left.bind (run row27704Orientation.signs 8 0xa1b5ba81a081a082b132b26382302130) = box27704_13_gram18_run0 :=
  box27704_13_gram18_run0_eq

private def box27704_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram18_run0 0 0 0 8 (64923054084600) false).map Grid.toRows)
private def box27704_13_gram18_left : Option (Grid 12) := box27704_13_gram18_leftRows.map Grid.ofRows
private theorem box27704_13_gram18_left_eq : splitChild? row27704Orientation.signs box27704_13_gram18_run0 0 0 0 8 (64923054084600) false = box27704_13_gram18_left := by decide +kernel

private def box27704_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram18_run0 0 0 0 8 (64923054084600) true).map Grid.toRows)
private def box27704_13_gram18_right : Option (Grid 12) := box27704_13_gram18_rightRows.map Grid.ofRows
private theorem box27704_13_gram18_right_eq : splitChild? row27704Orientation.signs box27704_13_gram18_run0 0 0 0 8 (64923054084600) true = box27704_13_gram18_right := by decide +kernel

private def box27704_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram18_left.bind (run row27704Orientation.signs 12 0x42a7a481a28142818490a1b59083b1824081849082308130))).map Grid.toRows)
private def box27704_13_gram19_run0 : Option (Grid 12) := box27704_13_gram19_run0Rows.map Grid.ofRows
private theorem box27704_13_gram19_run0_eq : (box27704_13_gram18_left.bind (run row27704Orientation.signs 12 0x42a7a481a28142818490a1b59083b1824081849082308130)) = box27704_13_gram19_run0 := by decide +kernel

private theorem box27704_13_gram19_run : box27704_13_gram18_left.bind (run row27704Orientation.signs 12 0x42a7a481a28142818490a1b59083b1824081849082308130) = box27704_13_gram19_run0 :=
  box27704_13_gram19_run0_eq

def box27704_13_gram19 : Tree 12 := .close 12 0x42a7a481a28142818490a1b59083b1824081849082308130
private theorem box27704_13_gram19_checked : box27704_13_gram19.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram19_run (by decide +kernel)

private def box27704_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram18_right.bind (run row27704Orientation.signs 19 0xa274a472a481a2814281849042a7a1b5a2749083b182a472a481a28142814081a48082308130))).map Grid.toRows)
private def box27704_13_gram20_run0 : Option (Grid 12) := box27704_13_gram20_run0Rows.map Grid.ofRows
private theorem box27704_13_gram20_run0_eq : (box27704_13_gram18_right.bind (run row27704Orientation.signs 19 0xa274a472a481a2814281849042a7a1b5a2749083b182a472a481a28142814081a48082308130)) = box27704_13_gram20_run0 := by decide +kernel

private theorem box27704_13_gram20_run : box27704_13_gram18_right.bind (run row27704Orientation.signs 19 0xa274a472a481a2814281849042a7a1b5a2749083b182a472a481a28142814081a48082308130) = box27704_13_gram20_run0 :=
  box27704_13_gram20_run0_eq

def box27704_13_gram20 : Tree 12 := .close 19 0xa274a472a481a2814281849042a7a1b5a2749083b182a472a481a28142814081a48082308130
private theorem box27704_13_gram20_checked : box27704_13_gram20.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram20_run (by decide +kernel)

def box27704_13_gram18 : Tree 12 := .split 8 0xa1b5ba81a081a082b132b26382302130 0 8 (64923054084600) box27704_13_gram19 box27704_13_gram20
private theorem box27704_13_gram18_checked : box27704_13_gram18.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram18_run box27704_13_gram18_left_eq box27704_13_gram18_right_eq box27704_13_gram19_checked box27704_13_gram20_checked

private def box27704_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram17_right.bind (run row27704Orientation.signs 3 0xb132b2632130))).map Grid.toRows)
private def box27704_13_gram21_run0 : Option (Grid 12) := box27704_13_gram21_run0Rows.map Grid.ofRows
private theorem box27704_13_gram21_run0_eq : (box27704_13_gram17_right.bind (run row27704Orientation.signs 3 0xb132b2632130)) = box27704_13_gram21_run0 := by decide +kernel

private theorem box27704_13_gram21_run : box27704_13_gram17_right.bind (run row27704Orientation.signs 3 0xb132b2632130) = box27704_13_gram21_run0 :=
  box27704_13_gram21_run0_eq

private def box27704_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram21_run0 0 0 0 8 (64923054084600) false).map Grid.toRows)
private def box27704_13_gram21_left : Option (Grid 12) := box27704_13_gram21_leftRows.map Grid.ofRows
private theorem box27704_13_gram21_left_eq : splitChild? row27704Orientation.signs box27704_13_gram21_run0 0 0 0 8 (64923054084600) false = box27704_13_gram21_left := by decide +kernel

private def box27704_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram21_run0 0 0 0 8 (64923054084600) true).map Grid.toRows)
private def box27704_13_gram21_right : Option (Grid 12) := box27704_13_gram21_rightRows.map Grid.ofRows
private theorem box27704_13_gram21_right_eq : splitChild? row27704Orientation.signs box27704_13_gram21_run0 0 0 0 8 (64923054084600) true = box27704_13_gram21_right := by decide +kernel

private def box27704_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram21_left.bind (run row27704Orientation.signs 32 0xa472a481a281a165a27465b3a182a621a490a6b865b8a1b5a274a082ba32a6814281854154318621a4908490a4804380a287a382a0828742613240818490a28761b59083b1828742428182308130))).map Grid.toRows)
private def box27704_13_gram22_run0 : Option (Grid 12) := box27704_13_gram22_run0Rows.map Grid.ofRows
private theorem box27704_13_gram22_run0_eq : (box27704_13_gram21_left.bind (run row27704Orientation.signs 32 0xa472a481a281a165a27465b3a182a621a490a6b865b8a1b5a274a082ba32a6814281854154318621a4908490a4804380a287a382a0828742613240818490a28761b59083b1828742428182308130)) = box27704_13_gram22_run0 := by decide +kernel

private def box27704_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram22_run0.bind (run row27704Orientation.signs 7 0xa472a481a281a165a27465b3a182))).map Grid.toRows)
private def box27704_13_gram22_run32 : Option (Grid 12) := box27704_13_gram22_run32Rows.map Grid.ofRows
private theorem box27704_13_gram22_run32_eq : (box27704_13_gram22_run0.bind (run row27704Orientation.signs 7 0xa472a481a281a165a27465b3a182)) = box27704_13_gram22_run32 := by decide +kernel

private theorem box27704_13_gram22_run : box27704_13_gram21_left.bind (run row27704Orientation.signs 39 0xa472a481a281a165a27465b3a182a621a490a6b865b8a1b5a274a082ba32a6814281854154318621a4908490a4804380a287a382a0828742613240818490a28761b59083b1828742428182308130) = box27704_13_gram22_run32 :=
  run_from_eq row27704Orientation.signs 32 7 0xa472a481a281a165a27465b3a182a621a490a6b865b8a1b5a274a082ba32a6814281854154318621a4908490a4804380a287a382a0828742613240818490a28761b59083b1828742428182308130 box27704_13_gram22_run0_eq (box27704_13_gram22_run32_eq)

def box27704_13_gram22 : Tree 12 := .close 39 0xa472a481a281a165a27465b3a182a621a490a6b865b8a1b5a274a082ba32a6814281854154318621a4908490a4804380a287a382a0828742613240818490a28761b59083b1828742428182308130
private theorem box27704_13_gram22_checked : box27704_13_gram22.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram22_run (by decide +kernel)

private def box27704_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram21_right.bind (run row27704Orientation.signs 32 0x21a8a1b5a274a472ba32a281a490a1b5a274a382a182a082ba32a490a4804280a274a382a0824081a4908490a4804280a287a0828742428140818490a287a08390838742428140818741849082308130))).map Grid.toRows)
private def box27704_13_gram23_run0 : Option (Grid 12) := box27704_13_gram23_run0Rows.map Grid.ofRows
private theorem box27704_13_gram23_run0_eq : (box27704_13_gram21_right.bind (run row27704Orientation.signs 32 0x21a8a1b5a274a472ba32a281a490a1b5a274a382a182a082ba32a490a4804280a274a382a0824081a4908490a4804280a287a0828742428140818490a287a08390838742428140818741849082308130)) = box27704_13_gram23_run0 := by decide +kernel

private def box27704_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram23_run0.bind (run row27704Orientation.signs 8 0x21a8a1b5a274a472ba32a281a490a1b5))).map Grid.toRows)
private def box27704_13_gram23_run32 : Option (Grid 12) := box27704_13_gram23_run32Rows.map Grid.ofRows
private theorem box27704_13_gram23_run32_eq : (box27704_13_gram23_run0.bind (run row27704Orientation.signs 8 0x21a8a1b5a274a472ba32a281a490a1b5)) = box27704_13_gram23_run32 := by decide +kernel

private theorem box27704_13_gram23_run : box27704_13_gram21_right.bind (run row27704Orientation.signs 40 0x21a8a1b5a274a472ba32a281a490a1b5a274a382a182a082ba32a490a4804280a274a382a0824081a4908490a4804280a287a0828742428140818490a287a08390838742428140818741849082308130) = box27704_13_gram23_run32 :=
  run_from_eq row27704Orientation.signs 32 8 0x21a8a1b5a274a472ba32a281a490a1b5a274a382a182a082ba32a490a4804280a274a382a0824081a4908490a4804280a287a0828742428140818490a287a08390838742428140818741849082308130 box27704_13_gram23_run0_eq (box27704_13_gram23_run32_eq)

def box27704_13_gram23 : Tree 12 := .close 40 0x21a8a1b5a274a472ba32a281a490a1b5a274a382a182a082ba32a490a4804280a274a382a0824081a4908490a4804280a287a0828742428140818490a287a08390838742428140818741849082308130
private theorem box27704_13_gram23_checked : box27704_13_gram23.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram23_run (by decide +kernel)

def box27704_13_gram21 : Tree 12 := .split 3 0xb132b2632130 0 8 (64923054084600) box27704_13_gram22 box27704_13_gram23
private theorem box27704_13_gram21_checked : box27704_13_gram21.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram21_run box27704_13_gram21_left_eq box27704_13_gram21_right_eq box27704_13_gram22_checked box27704_13_gram23_checked

def box27704_13_gram17 : Tree 12 := .split 12 0x4081849040818490b2964081923184909180908340818130 2 3 (75629228679129) box27704_13_gram18 box27704_13_gram21
private theorem box27704_13_gram17_checked : box27704_13_gram17.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram17_run box27704_13_gram17_left_eq box27704_13_gram17_right_eq box27704_13_gram18_checked box27704_13_gram21_checked

def box27704_13_gram11 : Tree 12 := .split 1 0x2130 0 8 (53843290103756) box27704_13_gram12 box27704_13_gram17
private theorem box27704_13_gram11_checked : box27704_13_gram11.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram11_run box27704_13_gram11_left_eq box27704_13_gram11_right_eq box27704_13_gram12_checked box27704_13_gram17_checked

def box27704_13_gram3 : Tree 12 := .split 1 0xb083 2 3 (59646916486862) box27704_13_gram4 box27704_13_gram11
theorem box27704_13_gram3_checked : box27704_13_gram3.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram3_run box27704_13_gram3_left_eq box27704_13_gram3_right_eq box27704_13_gram4_checked box27704_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
