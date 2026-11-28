module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box11.Bounds

/-! # Gram checks for row 6980 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram20_right.bind (run row6980Orientation.signs 8 0xb286728560838673816370637621827021707285867387538270538772858270728582708265706387536521))).map Grid.toRows)
private def box6980_11_gram60_run0 : Option (Grid 12) := box6980_11_gram60_run0Rows.map Grid.ofRows
private theorem box6980_11_gram60_run0_eq : (box6980_11_gram20_right.bind (run row6980Orientation.signs 8 0xb286728560838673816370637621827021707285867387538270538772858270728582708265706387536521)) = box6980_11_gram60_run0 := by decide +kernel

private def box6980_11_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram60_run0.bind (run row6980Orientation.signs 8 0xb2867285608386738163706376218270217072858673875382705387))).map Grid.toRows)
private def box6980_11_gram60_run8 : Option (Grid 12) := box6980_11_gram60_run8Rows.map Grid.ofRows
private theorem box6980_11_gram60_run8_eq : (box6980_11_gram60_run0.bind (run row6980Orientation.signs 8 0xb2867285608386738163706376218270217072858673875382705387)) = box6980_11_gram60_run8 := by decide +kernel

private def box6980_11_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram60_run8.bind (run row6980Orientation.signs 6 0xb28672856083867381637063))).map Grid.toRows)
private def box6980_11_gram60_run16 : Option (Grid 12) := box6980_11_gram60_run16Rows.map Grid.ofRows
private theorem box6980_11_gram60_run16_eq : (box6980_11_gram60_run8.bind (run row6980Orientation.signs 6 0xb28672856083867381637063)) = box6980_11_gram60_run16 := by decide +kernel

private theorem box6980_11_gram60_run : box6980_11_gram20_right.bind (run row6980Orientation.signs 22 0xb286728560838673816370637621827021707285867387538270538772858270728582708265706387536521) = box6980_11_gram60_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0xb286728560838673816370637621827021707285867387538270538772858270728582708265706387536521 box6980_11_gram60_run0_eq (run_from_eq row6980Orientation.signs 8 6 0xb2867285608386738163706376218270217072858673875382705387 box6980_11_gram60_run8_eq (box6980_11_gram60_run16_eq))

private def box6980_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram60_run16 0 0 3 4 (69636031779208) false).map Grid.toRows)
private def box6980_11_gram60_left : Option (Grid 12) := box6980_11_gram60_leftRows.map Grid.ofRows
private theorem box6980_11_gram60_left_eq : splitChild? row6980Orientation.signs box6980_11_gram60_run16 0 0 3 4 (69636031779208) false = box6980_11_gram60_left := by decide +kernel

private def box6980_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram60_run16 0 0 3 4 (69636031779208) true).map Grid.toRows)
private def box6980_11_gram60_right : Option (Grid 12) := box6980_11_gram60_rightRows.map Grid.ofRows
private theorem box6980_11_gram60_right_eq : splitChild? row6980Orientation.signs box6980_11_gram60_run16 0 0 3 4 (69636031779208) true = box6980_11_gram60_right := by decide +kernel

private def box6980_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram60_left.bind (run row6980Orientation.signs 2 0x42104031))).map Grid.toRows)
private def box6980_11_gram61_run0 : Option (Grid 12) := box6980_11_gram61_run0Rows.map Grid.ofRows
private theorem box6980_11_gram61_run0_eq : (box6980_11_gram60_left.bind (run row6980Orientation.signs 2 0x42104031)) = box6980_11_gram61_run0 := by decide +kernel

private theorem box6980_11_gram61_run : box6980_11_gram60_left.bind (run row6980Orientation.signs 2 0x42104031) = box6980_11_gram61_run0 :=
  box6980_11_gram61_run0_eq

private def box6980_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram61_run0 0 0 1 5 (-4275702526738) false).map Grid.toRows)
private def box6980_11_gram61_left : Option (Grid 12) := box6980_11_gram61_leftRows.map Grid.ofRows
private theorem box6980_11_gram61_left_eq : splitChild? row6980Orientation.signs box6980_11_gram61_run0 0 0 1 5 (-4275702526738) false = box6980_11_gram61_left := by decide +kernel

private def box6980_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram61_run0 0 0 1 5 (-4275702526738) true).map Grid.toRows)
private def box6980_11_gram61_right : Option (Grid 12) := box6980_11_gram61_rightRows.map Grid.ofRows
private theorem box6980_11_gram61_right_eq : splitChild? row6980Orientation.signs box6980_11_gram61_run0 0 0 1 5 (-4275702526738) true = box6980_11_gram61_right := by decide +kernel

private def box6980_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram61_left.bind (run row6980Orientation.signs 8 0x72512170608386737063715376515031))).map Grid.toRows)
private def box6980_11_gram62_run0 : Option (Grid 12) := box6980_11_gram62_run0Rows.map Grid.ofRows
private theorem box6980_11_gram62_run0_eq : (box6980_11_gram61_left.bind (run row6980Orientation.signs 8 0x72512170608386737063715376515031)) = box6980_11_gram62_run0 := by decide +kernel

private theorem box6980_11_gram62_run : box6980_11_gram61_left.bind (run row6980Orientation.signs 8 0x72512170608386737063715376515031) = box6980_11_gram62_run0 :=
  box6980_11_gram62_run0_eq

private def box6980_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram62_run0 0 0 3 4 (47566001092153) false).map Grid.toRows)
private def box6980_11_gram62_left : Option (Grid 12) := box6980_11_gram62_leftRows.map Grid.ofRows
private theorem box6980_11_gram62_left_eq : splitChild? row6980Orientation.signs box6980_11_gram62_run0 0 0 3 4 (47566001092153) false = box6980_11_gram62_left := by decide +kernel

private def box6980_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram62_run0 0 0 3 4 (47566001092153) true).map Grid.toRows)
private def box6980_11_gram62_right : Option (Grid 12) := box6980_11_gram62_rightRows.map Grid.ofRows
private theorem box6980_11_gram62_right_eq : splitChild? row6980Orientation.signs box6980_11_gram62_run0 0 0 3 4 (47566001092153) true = box6980_11_gram62_right := by decide +kernel

private def box6980_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram62_left.bind (run row6980Orientation.signs 2 0x50724031))).map Grid.toRows)
private def box6980_11_gram63_run0 : Option (Grid 12) := box6980_11_gram63_run0Rows.map Grid.ofRows
private theorem box6980_11_gram63_run0_eq : (box6980_11_gram62_left.bind (run row6980Orientation.signs 2 0x50724031)) = box6980_11_gram63_run0 := by decide +kernel

private theorem box6980_11_gram63_run : box6980_11_gram62_left.bind (run row6980Orientation.signs 2 0x50724031) = box6980_11_gram63_run0 :=
  box6980_11_gram63_run0_eq

private def box6980_11_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram63_run0 0 0 3 5 (-61508261301809) false).map Grid.toRows)
private def box6980_11_gram63_left : Option (Grid 12) := box6980_11_gram63_leftRows.map Grid.ofRows
private theorem box6980_11_gram63_left_eq : splitChild? row6980Orientation.signs box6980_11_gram63_run0 0 0 3 5 (-61508261301809) false = box6980_11_gram63_left := by decide +kernel

private def box6980_11_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram63_run0 0 0 3 5 (-61508261301809) true).map Grid.toRows)
private def box6980_11_gram63_right : Option (Grid 12) := box6980_11_gram63_rightRows.map Grid.ofRows
private theorem box6980_11_gram63_right_eq : splitChild? row6980Orientation.signs box6980_11_gram63_run0 0 0 3 5 (-61508261301809) true = box6980_11_gram63_right := by decide +kernel

private def box6980_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram63_left.bind (run row6980Orientation.signs 6 0x2170b5867063875376537153))).map Grid.toRows)
private def box6980_11_gram64_run0 : Option (Grid 12) := box6980_11_gram64_run0Rows.map Grid.ofRows
private theorem box6980_11_gram64_run0_eq : (box6980_11_gram63_left.bind (run row6980Orientation.signs 6 0x2170b5867063875376537153)) = box6980_11_gram64_run0 := by decide +kernel

private theorem box6980_11_gram64_run : box6980_11_gram63_left.bind (run row6980Orientation.signs 6 0x2170b5867063875376537153) = box6980_11_gram64_run0 :=
  box6980_11_gram64_run0_eq

private def box6980_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram64_run0 0 0 1 5 (-19508026627787) false).map Grid.toRows)
private def box6980_11_gram64_left : Option (Grid 12) := box6980_11_gram64_leftRows.map Grid.ofRows
private theorem box6980_11_gram64_left_eq : splitChild? row6980Orientation.signs box6980_11_gram64_run0 0 0 1 5 (-19508026627787) false = box6980_11_gram64_left := by decide +kernel

private def box6980_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram64_run0 0 0 1 5 (-19508026627787) true).map Grid.toRows)
private def box6980_11_gram64_right : Option (Grid 12) := box6980_11_gram64_rightRows.map Grid.ofRows
private theorem box6980_11_gram64_right_eq : splitChild? row6980Orientation.signs box6980_11_gram64_run0 0 0 1 5 (-19508026627787) true = box6980_11_gram64_right := by decide +kernel

private def box6980_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram64_left.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b2868673615391433251762165218270213032106153725132516521213032106153325165212130815371537052605232515031))).map Grid.toRows)
private def box6980_11_gram65_run0 : Option (Grid 12) := box6980_11_gram65_run0Rows.map Grid.ofRows
private theorem box6980_11_gram65_run0_eq : (box6980_11_gram64_left.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b2868673615391433251762165218270213032106153725132516521213032106153325165212130815371537052605232515031)) = box6980_11_gram65_run0 := by decide +kernel

private def box6980_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram65_run0.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b28686736153914332517621652182702130321061537251325165212130321061533251))).map Grid.toRows)
private def box6980_11_gram65_run8 : Option (Grid 12) := box6980_11_gram65_run8Rows.map Grid.ofRows
private theorem box6980_11_gram65_run8_eq : (box6980_11_gram65_run0.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b28686736153914332517621652182702130321061537251325165212130321061533251)) = box6980_11_gram65_run8 := by decide +kernel

private def box6980_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram65_run8.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b286867361539143325176216521827021303210))).map Grid.toRows)
private def box6980_11_gram65_run16 : Option (Grid 12) := box6980_11_gram65_run16Rows.map Grid.ofRows
private theorem box6980_11_gram65_run16_eq : (box6980_11_gram65_run8.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b286867361539143325176216521827021303210)) = box6980_11_gram65_run16 := by decide +kernel

private def box6980_11_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram65_run16.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b2868673))).map Grid.toRows)
private def box6980_11_gram65_run24 : Option (Grid 12) := box6980_11_gram65_run24Rows.map Grid.ofRows
private theorem box6980_11_gram65_run24_eq : (box6980_11_gram65_run16.bind (run row6980Orientation.signs 8 0x9143b162b1529381325121303210b586b2868673)) = box6980_11_gram65_run24 := by decide +kernel

private def box6980_11_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram65_run24.bind (run row6980Orientation.signs 2 0x9143b162))).map Grid.toRows)
private def box6980_11_gram65_run32 : Option (Grid 12) := box6980_11_gram65_run32Rows.map Grid.ofRows
private theorem box6980_11_gram65_run32_eq : (box6980_11_gram65_run24.bind (run row6980Orientation.signs 2 0x9143b162)) = box6980_11_gram65_run32 := by decide +kernel

private theorem box6980_11_gram65_run : box6980_11_gram64_left.bind (run row6980Orientation.signs 34 0x9143b162b1529381325121303210b586b2868673615391433251762165218270213032106153725132516521213032106153325165212130815371537052605232515031) = box6980_11_gram65_run32 :=
  run_from_eq row6980Orientation.signs 8 26 0x9143b162b1529381325121303210b586b2868673615391433251762165218270213032106153725132516521213032106153325165212130815371537052605232515031 box6980_11_gram65_run0_eq (run_from_eq row6980Orientation.signs 8 18 0x9143b162b1529381325121303210b586b28686736153914332517621652182702130321061537251325165212130321061533251 box6980_11_gram65_run8_eq (run_from_eq row6980Orientation.signs 8 10 0x9143b162b1529381325121303210b586b286867361539143325176216521827021303210 box6980_11_gram65_run16_eq (run_from_eq row6980Orientation.signs 8 2 0x9143b162b1529381325121303210b586b2868673 box6980_11_gram65_run24_eq (box6980_11_gram65_run32_eq))))

private def box6980_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram65_run32 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box6980_11_gram65_left : Option (Grid 12) := box6980_11_gram65_leftRows.map Grid.ofRows
private theorem box6980_11_gram65_left_eq : splitChild? row6980Orientation.signs box6980_11_gram65_run32 0 0 3 4 (36530985748625) false = box6980_11_gram65_left := by decide +kernel

private def box6980_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram65_run32 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box6980_11_gram65_right : Option (Grid 12) := box6980_11_gram65_rightRows.map Grid.ofRows
private theorem box6980_11_gram65_right_eq : splitChild? row6980Orientation.signs box6980_11_gram65_run32 0 0 3 4 (36530985748625) true = box6980_11_gram65_right := by decide +kernel

private def box6980_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram65_left.bind (run row6980Orientation.signs 8 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072b5627431543140316521742142302130))).map Grid.toRows)
private def box6980_11_gram66_run0 : Option (Grid 12) := box6980_11_gram66_run0Rows.map Grid.ofRows
private theorem box6980_11_gram66_run0_eq : (box6980_11_gram65_left.bind (run row6980Orientation.signs 8 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072b5627431543140316521742142302130)) = box6980_11_gram66_run0 := by decide +kernel

private def box6980_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram66_run0.bind (run row6980Orientation.signs 8 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072))).map Grid.toRows)
private def box6980_11_gram66_run8 : Option (Grid 12) := box6980_11_gram66_run8Rows.map Grid.ofRows
private theorem box6980_11_gram66_run8_eq : (box6980_11_gram66_run0.bind (run row6980Orientation.signs 8 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072)) = box6980_11_gram66_run8 := by decide +kernel

private def box6980_11_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram66_run8.bind (run row6980Orientation.signs 8 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453))).map Grid.toRows)
private def box6980_11_gram66_run16 : Option (Grid 12) := box6980_11_gram66_run16Rows.map Grid.ofRows
private theorem box6980_11_gram66_run16_eq : (box6980_11_gram66_run8.bind (run row6980Orientation.signs 8 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453)) = box6980_11_gram66_run16 := by decide +kernel

private def box6980_11_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram66_run16.bind (run row6980Orientation.signs 7 0x6541546064bab465a651b45164ba))).map Grid.toRows)
private def box6980_11_gram66_run24 : Option (Grid 12) := box6980_11_gram66_run24Rows.map Grid.ofRows
private theorem box6980_11_gram66_run24_eq : (box6980_11_gram66_run16.bind (run row6980Orientation.signs 7 0x6541546064bab465a651b45164ba)) = box6980_11_gram66_run24 := by decide +kernel

private theorem box6980_11_gram66_run : box6980_11_gram65_left.bind (run row6980Orientation.signs 31 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072b5627431543140316521742142302130) = box6980_11_gram66_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072b5627431543140316521742142302130 box6980_11_gram66_run0_eq (run_from_eq row6980Orientation.signs 8 15 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072 box6980_11_gram66_run8_eq (run_from_eq row6980Orientation.signs 8 7 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453 box6980_11_gram66_run16_eq (box6980_11_gram66_run24_eq)))

def box6980_11_gram66 : Tree 12 := .close 31 0x6541546064bab465a651b45164bab432a571b461a651b351b165a1746453b5a1a571742154214230b1a4a1745072b5627431543140316521742142302130
private theorem box6980_11_gram66_checked : box6980_11_gram66.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram66_run (by decide +kernel)

private def box6980_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram65_right.bind (run row6980Orientation.signs 8 0x6541542164b9429896859285827586736153b4616451954184315431762165215421423021303210))).map Grid.toRows)
private def box6980_11_gram67_run0 : Option (Grid 12) := box6980_11_gram67_run0Rows.map Grid.ofRows
private theorem box6980_11_gram67_run0_eq : (box6980_11_gram65_right.bind (run row6980Orientation.signs 8 0x6541542164b9429896859285827586736153b4616451954184315431762165215421423021303210)) = box6980_11_gram67_run0 := by decide +kernel

private def box6980_11_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram67_run0.bind (run row6980Orientation.signs 8 0x6541542164b9429896859285827586736153b46164519541))).map Grid.toRows)
private def box6980_11_gram67_run8 : Option (Grid 12) := box6980_11_gram67_run8Rows.map Grid.ofRows
private theorem box6980_11_gram67_run8_eq : (box6980_11_gram67_run0.bind (run row6980Orientation.signs 8 0x6541542164b9429896859285827586736153b46164519541)) = box6980_11_gram67_run8 := by decide +kernel

private def box6980_11_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram67_run8.bind (run row6980Orientation.signs 4 0x6541542164b94298))).map Grid.toRows)
private def box6980_11_gram67_run16 : Option (Grid 12) := box6980_11_gram67_run16Rows.map Grid.ofRows
private theorem box6980_11_gram67_run16_eq : (box6980_11_gram67_run8.bind (run row6980Orientation.signs 4 0x6541542164b94298)) = box6980_11_gram67_run16 := by decide +kernel

private theorem box6980_11_gram67_run : box6980_11_gram65_right.bind (run row6980Orientation.signs 20 0x6541542164b9429896859285827586736153b4616451954184315431762165215421423021303210) = box6980_11_gram67_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x6541542164b9429896859285827586736153b4616451954184315431762165215421423021303210 box6980_11_gram67_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x6541542164b9429896859285827586736153b46164519541 box6980_11_gram67_run8_eq (box6980_11_gram67_run16_eq))

def box6980_11_gram67 : Tree 12 := .close 20 0x6541542164b9429896859285827586736153b4616451954184315431762165215421423021303210
private theorem box6980_11_gram67_checked : box6980_11_gram67.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram67_run (by decide +kernel)

def box6980_11_gram65 : Tree 12 := .split 34 0x9143b162b1529381325121303210b586b2868673615391433251762165218270213032106153725132516521213032106153325165212130815371537052605232515031 3 4 (36530985748625) box6980_11_gram66 box6980_11_gram67
private theorem box6980_11_gram65_checked : box6980_11_gram65.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram64_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram65_run box6980_11_gram65_left_eq box6980_11_gram65_right_eq box6980_11_gram66_checked box6980_11_gram67_checked

private def box6980_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram64_right.bind (run row6980Orientation.signs 8 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b15272513251217071536153705272515031))).map Grid.toRows)
private def box6980_11_gram68_run0 : Option (Grid 12) := box6980_11_gram68_run0Rows.map Grid.ofRows
private theorem box6980_11_gram68_run0_eq : (box6980_11_gram64_right.bind (run row6980Orientation.signs 8 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b15272513251217071536153705272515031)) = box6980_11_gram68_run0 := by decide +kernel

private def box6980_11_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram68_run0.bind (run row6980Orientation.signs 8 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b152))).map Grid.toRows)
private def box6980_11_gram68_run8 : Option (Grid 12) := box6980_11_gram68_run8Rows.map Grid.ofRows
private theorem box6980_11_gram68_run8_eq : (box6980_11_gram68_run0.bind (run row6980Orientation.signs 8 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b152)) = box6980_11_gram68_run8 := by decide +kernel

private def box6980_11_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram68_run8.bind (run row6980Orientation.signs 8 0x3275b36591439381b351b165b1a4a17481539143b5626521742121704230))).map Grid.toRows)
private def box6980_11_gram68_run16 : Option (Grid 12) := box6980_11_gram68_run16Rows.map Grid.ofRows
private theorem box6980_11_gram68_run16_eq : (box6980_11_gram68_run8.bind (run row6980Orientation.signs 8 0x3275b36591439381b351b165b1a4a17481539143b5626521742121704230)) = box6980_11_gram68_run16 := by decide +kernel

private def box6980_11_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram68_run16.bind (run row6980Orientation.signs 7 0x3275b36591439381b351b165b1a4))).map Grid.toRows)
private def box6980_11_gram68_run24 : Option (Grid 12) := box6980_11_gram68_run24Rows.map Grid.ofRows
private theorem box6980_11_gram68_run24_eq : (box6980_11_gram68_run16.bind (run row6980Orientation.signs 7 0x3275b36591439381b351b165b1a4)) = box6980_11_gram68_run24 := by decide +kernel

private theorem box6980_11_gram68_run : box6980_11_gram64_right.bind (run row6980Orientation.signs 31 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b15272513251217071536153705272515031) = box6980_11_gram68_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b15272513251217071536153705272515031 box6980_11_gram68_run0_eq (run_from_eq row6980Orientation.signs 8 15 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b152 box6980_11_gram68_run8_eq (run_from_eq row6980Orientation.signs 8 7 0x3275b36591439381b351b165b1a4a17481539143b5626521742121704230 box6980_11_gram68_run16_eq (box6980_11_gram68_run24_eq)))

private def box6980_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram68_run24 0 0 3 4 (36530985748625) false).map Grid.toRows)
private def box6980_11_gram68_left : Option (Grid 12) := box6980_11_gram68_leftRows.map Grid.ofRows
private theorem box6980_11_gram68_left_eq : splitChild? row6980Orientation.signs box6980_11_gram68_run24 0 0 3 4 (36530985748625) false = box6980_11_gram68_left := by decide +kernel

private def box6980_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram68_run24 0 0 3 4 (36530985748625) true).map Grid.toRows)
private def box6980_11_gram68_right : Option (Grid 12) := box6980_11_gram68_rightRows.map Grid.ofRows
private theorem box6980_11_gram68_right_eq : splitChild? row6980Orientation.signs box6980_11_gram68_run24 0 0 3 4 (36530985748625) true = box6980_11_gram68_right := by decide +kernel

private def box6980_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram68_left.bind (run row6980Orientation.signs 8 0x321021b6b194b243b432b25142704230b365b5439143743154314031542142303210))).map Grid.toRows)
private def box6980_11_gram69_run0 : Option (Grid 12) := box6980_11_gram69_run0Rows.map Grid.ofRows
private theorem box6980_11_gram69_run0_eq : (box6980_11_gram68_left.bind (run row6980Orientation.signs 8 0x321021b6b194b243b432b25142704230b365b5439143743154314031542142303210)) = box6980_11_gram69_run0 := by decide +kernel

private def box6980_11_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram69_run0.bind (run row6980Orientation.signs 8 0x321021b6b194b243b432b25142704230b365))).map Grid.toRows)
private def box6980_11_gram69_run8 : Option (Grid 12) := box6980_11_gram69_run8Rows.map Grid.ofRows
private theorem box6980_11_gram69_run8_eq : (box6980_11_gram69_run0.bind (run row6980Orientation.signs 8 0x321021b6b194b243b432b25142704230b365)) = box6980_11_gram69_run8 := by decide +kernel

private def box6980_11_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram69_run8.bind (run row6980Orientation.signs 1 0x3210))).map Grid.toRows)
private def box6980_11_gram69_run16 : Option (Grid 12) := box6980_11_gram69_run16Rows.map Grid.ofRows
private theorem box6980_11_gram69_run16_eq : (box6980_11_gram69_run8.bind (run row6980Orientation.signs 1 0x3210)) = box6980_11_gram69_run16 := by decide +kernel

private theorem box6980_11_gram69_run : box6980_11_gram68_left.bind (run row6980Orientation.signs 17 0x321021b6b194b243b432b25142704230b365b5439143743154314031542142303210) = box6980_11_gram69_run16 :=
  run_from_eq row6980Orientation.signs 8 9 0x321021b6b194b243b432b25142704230b365b5439143743154314031542142303210 box6980_11_gram69_run0_eq (run_from_eq row6980Orientation.signs 8 1 0x321021b6b194b243b432b25142704230b365 box6980_11_gram69_run8_eq (box6980_11_gram69_run16_eq))

def box6980_11_gram69 : Tree 12 := .close 17 0x321021b6b194b243b432b25142704230b365b5439143743154314031542142303210
private theorem box6980_11_gram69_checked : box6980_11_gram69.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram68_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram69_run (by decide +kernel)

private def box6980_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram68_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230))).map Grid.toRows)
private def box6980_11_gram70_run0 : Option (Grid 12) := box6980_11_gram70_run0Rows.map Grid.ofRows
private theorem box6980_11_gram70_run0_eq : (box6980_11_gram68_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230)) = box6980_11_gram70_run0 := by decide +kernel

private theorem box6980_11_gram70_run : box6980_11_gram68_right.bind (run row6980Orientation.signs 8 0x64b99685b45364519541543154214230) = box6980_11_gram70_run0 :=
  box6980_11_gram70_run0_eq

def box6980_11_gram70 : Tree 12 := .close 8 0x64b99685b45364519541543154214230
private theorem box6980_11_gram70_checked : box6980_11_gram70.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram68_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram70_run (by decide +kernel)

def box6980_11_gram68 : Tree 12 := .split 31 0x3275b36591439381b351b165b1a4a17481539143b56265217421217042305310b58686735072715272512170b15272513251217071536153705272515031 3 4 (36530985748625) box6980_11_gram69 box6980_11_gram70
private theorem box6980_11_gram68_checked : box6980_11_gram68.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram64_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram68_run box6980_11_gram68_left_eq box6980_11_gram68_right_eq box6980_11_gram69_checked box6980_11_gram70_checked

def box6980_11_gram64 : Tree 12 := .split 6 0x2170b5867063875376537153 1 5 (-19508026627787) box6980_11_gram65 box6980_11_gram68
private theorem box6980_11_gram64_checked : box6980_11_gram64.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram63_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram64_run box6980_11_gram64_left_eq box6980_11_gram64_right_eq box6980_11_gram65_checked box6980_11_gram68_checked

private def box6980_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram63_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_11_gram71_run0 : Option (Grid 12) := box6980_11_gram71_run0Rows.map Grid.ofRows
private theorem box6980_11_gram71_run0_eq : (box6980_11_gram63_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_11_gram71_run0 := by decide +kernel

private theorem box6980_11_gram71_run : box6980_11_gram63_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_11_gram71_run0 :=
  box6980_11_gram71_run0_eq

def box6980_11_gram71 : Tree 12 := .close 1 0x3150
private theorem box6980_11_gram71_checked : box6980_11_gram71.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram63_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram71_run (by decide +kernel)

def box6980_11_gram63 : Tree 12 := .split 2 0x50724031 3 5 (-61508261301809) box6980_11_gram64 box6980_11_gram71
private theorem box6980_11_gram63_checked : box6980_11_gram63.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram62_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram63_run box6980_11_gram63_left_eq box6980_11_gram63_right_eq box6980_11_gram64_checked box6980_11_gram71_checked

private def box6980_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram62_right.bind (run row6980Orientation.signs 8 0x654164baa65164516521b4702130a574a1747453b0623251543154103210b286547340318270))).map Grid.toRows)
private def box6980_11_gram72_run0 : Option (Grid 12) := box6980_11_gram72_run0Rows.map Grid.ofRows
private theorem box6980_11_gram72_run0_eq : (box6980_11_gram62_right.bind (run row6980Orientation.signs 8 0x654164baa65164516521b4702130a574a1747453b0623251543154103210b286547340318270)) = box6980_11_gram72_run0 := by decide +kernel

private def box6980_11_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram72_run0.bind (run row6980Orientation.signs 8 0x654164baa65164516521b4702130a574a1747453b062))).map Grid.toRows)
private def box6980_11_gram72_run8 : Option (Grid 12) := box6980_11_gram72_run8Rows.map Grid.ofRows
private theorem box6980_11_gram72_run8_eq : (box6980_11_gram72_run0.bind (run row6980Orientation.signs 8 0x654164baa65164516521b4702130a574a1747453b062)) = box6980_11_gram72_run8 := by decide +kernel

private def box6980_11_gram72_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram72_run8.bind (run row6980Orientation.signs 3 0x654164baa651))).map Grid.toRows)
private def box6980_11_gram72_run16 : Option (Grid 12) := box6980_11_gram72_run16Rows.map Grid.ofRows
private theorem box6980_11_gram72_run16_eq : (box6980_11_gram72_run8.bind (run row6980Orientation.signs 3 0x654164baa651)) = box6980_11_gram72_run16 := by decide +kernel

private theorem box6980_11_gram72_run : box6980_11_gram62_right.bind (run row6980Orientation.signs 19 0x654164baa65164516521b4702130a574a1747453b0623251543154103210b286547340318270) = box6980_11_gram72_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x654164baa65164516521b4702130a574a1747453b0623251543154103210b286547340318270 box6980_11_gram72_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x654164baa65164516521b4702130a574a1747453b062 box6980_11_gram72_run8_eq (box6980_11_gram72_run16_eq))

def box6980_11_gram72 : Tree 12 := .close 19 0x654164baa65164516521b4702130a574a1747453b0623251543154103210b286547340318270
private theorem box6980_11_gram72_checked : box6980_11_gram72.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram72_run (by decide +kernel)

def box6980_11_gram62 : Tree 12 := .split 8 0x72512170608386737063715376515031 3 4 (47566001092153) box6980_11_gram63 box6980_11_gram72
private theorem box6980_11_gram62_checked : box6980_11_gram62.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram62_run box6980_11_gram62_left_eq box6980_11_gram62_right_eq box6980_11_gram63_checked box6980_11_gram72_checked

private def box6980_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram61_right.bind (run row6980Orientation.signs 8 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072715272512170715272512170531074837063765350727152725121705310507270526052725150312170))).map Grid.toRows)
private def box6980_11_gram73_run0 : Option (Grid 12) := box6980_11_gram73_run0Rows.map Grid.ofRows
private theorem box6980_11_gram73_run0_eq : (box6980_11_gram61_right.bind (run row6980Orientation.signs 8 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072715272512170715272512170531074837063765350727152725121705310507270526052725150312170)) = box6980_11_gram73_run0 := by decide +kernel

private def box6980_11_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_run0.bind (run row6980Orientation.signs 8 0x21703275706387537653715272514270217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121707152725121705310748370637653507271527251))).map Grid.toRows)
private def box6980_11_gram73_run8 : Option (Grid 12) := box6980_11_gram73_run8Rows.map Grid.ofRows
private theorem box6980_11_gram73_run8_eq : (box6980_11_gram73_run0.bind (run row6980Orientation.signs 8 0x21703275706387537653715272514270217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121707152725121705310748370637653507271527251)) = box6980_11_gram73_run8 := by decide +kernel

private def box6980_11_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_run8.bind (run row6980Orientation.signs 8 0x217032757063875376537152725142702170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217071527251))).map Grid.toRows)
private def box6980_11_gram73_run16 : Option (Grid 12) := box6980_11_gram73_run16Rows.map Grid.ofRows
private theorem box6980_11_gram73_run16_eq : (box6980_11_gram73_run8.bind (run row6980Orientation.signs 8 0x217032757063875376537152725142702170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217071527251)) = box6980_11_gram73_run16 := by decide +kernel

private def box6980_11_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_run16.bind (run row6980Orientation.signs 8 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310))).map Grid.toRows)
private def box6980_11_gram73_run24 : Option (Grid 12) := box6980_11_gram73_run24Rows.map Grid.ofRows
private theorem box6980_11_gram73_run24_eq : (box6980_11_gram73_run16.bind (run row6980Orientation.signs 8 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310)) = box6980_11_gram73_run24 := by decide +kernel

private def box6980_11_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_run24.bind (run row6980Orientation.signs 8 0x21703275706387537653715272514270217053107063765350727152725121705310706376535072715272512170))).map Grid.toRows)
private def box6980_11_gram73_run32 : Option (Grid 12) := box6980_11_gram73_run32Rows.map Grid.ofRows
private theorem box6980_11_gram73_run32_eq : (box6980_11_gram73_run24.bind (run row6980Orientation.signs 8 0x21703275706387537653715272514270217053107063765350727152725121705310706376535072715272512170)) = box6980_11_gram73_run32 := by decide +kernel

private def box6980_11_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_run32.bind (run row6980Orientation.signs 8 0x217032757063875376537152725142702170531070637653507271527251))).map Grid.toRows)
private def box6980_11_gram73_run40 : Option (Grid 12) := box6980_11_gram73_run40Rows.map Grid.ofRows
private theorem box6980_11_gram73_run40_eq : (box6980_11_gram73_run32.bind (run row6980Orientation.signs 8 0x217032757063875376537152725142702170531070637653507271527251)) = box6980_11_gram73_run40 := by decide +kernel

private def box6980_11_gram73_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_run40.bind (run row6980Orientation.signs 7 0x2170327570638753765371527251))).map Grid.toRows)
private def box6980_11_gram73_run48 : Option (Grid 12) := box6980_11_gram73_run48Rows.map Grid.ofRows
private theorem box6980_11_gram73_run48_eq : (box6980_11_gram73_run40.bind (run row6980Orientation.signs 7 0x2170327570638753765371527251)) = box6980_11_gram73_run48 := by decide +kernel

private theorem box6980_11_gram73_run : box6980_11_gram61_right.bind (run row6980Orientation.signs 55 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072715272512170715272512170531074837063765350727152725121705310507270526052725150312170) = box6980_11_gram73_run48 :=
  run_from_eq row6980Orientation.signs 8 47 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072715272512170715272512170531074837063765350727152725121705310507270526052725150312170 box6980_11_gram73_run0_eq (run_from_eq row6980Orientation.signs 8 39 0x21703275706387537653715272514270217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121707152725121705310748370637653507271527251 box6980_11_gram73_run8_eq (run_from_eq row6980Orientation.signs 8 31 0x217032757063875376537152725142702170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217071527251 box6980_11_gram73_run16_eq (run_from_eq row6980Orientation.signs 8 23 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310 box6980_11_gram73_run24_eq (run_from_eq row6980Orientation.signs 8 15 0x21703275706387537653715272514270217053107063765350727152725121705310706376535072715272512170 box6980_11_gram73_run32_eq (run_from_eq row6980Orientation.signs 8 7 0x217032757063875376537152725142702170531070637653507271527251 box6980_11_gram73_run40_eq (box6980_11_gram73_run48_eq))))))

private def box6980_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram73_run48 0 0 3 4 (47566001092153) false).map Grid.toRows)
private def box6980_11_gram73_left : Option (Grid 12) := box6980_11_gram73_leftRows.map Grid.ofRows
private theorem box6980_11_gram73_left_eq : splitChild? row6980Orientation.signs box6980_11_gram73_run48 0 0 3 4 (47566001092153) false = box6980_11_gram73_left := by decide +kernel

private def box6980_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram73_run48 0 0 3 4 (47566001092153) true).map Grid.toRows)
private def box6980_11_gram73_right : Option (Grid 12) := box6980_11_gram73_rightRows.map Grid.ofRows
private theorem box6980_11_gram73_right_eq : splitChild? row6980Orientation.signs box6980_11_gram73_run48 0 0 3 4 (47566001092153) true = box6980_11_gram73_right := by decide +kernel

private theorem box6980_11_gram74_run : box6980_11_gram73_left.bind (run row6980Orientation.signs 0 0x0) = box6980_11_gram73_left :=
  run_from_zero row6980Orientation.signs 0 box6980_11_gram73_left

private def box6980_11_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram73_left 0 0 1 5 (10956621574311) false).map Grid.toRows)
private def box6980_11_gram74_left : Option (Grid 12) := box6980_11_gram74_leftRows.map Grid.ofRows
private theorem box6980_11_gram74_left_eq : splitChild? row6980Orientation.signs box6980_11_gram73_left 0 0 1 5 (10956621574311) false = box6980_11_gram74_left := by decide +kernel

private def box6980_11_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_11_gram73_left 0 0 1 5 (10956621574311) true).map Grid.toRows)
private def box6980_11_gram74_right : Option (Grid 12) := box6980_11_gram74_rightRows.map Grid.ofRows
private theorem box6980_11_gram74_right_eq : splitChild? row6980Orientation.signs box6980_11_gram73_left 0 0 1 5 (10956621574311) true = box6980_11_gram74_right := by decide +kernel

private def box6980_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram74_left.bind (run row6980Orientation.signs 8 0x3210327521755173715221707130705272515031))).map Grid.toRows)
private def box6980_11_gram75_run0 : Option (Grid 12) := box6980_11_gram75_run0Rows.map Grid.ofRows
private theorem box6980_11_gram75_run0_eq : (box6980_11_gram74_left.bind (run row6980Orientation.signs 8 0x3210327521755173715221707130705272515031)) = box6980_11_gram75_run0 := by decide +kernel

private def box6980_11_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram75_run0.bind (run row6980Orientation.signs 2 0x32103275))).map Grid.toRows)
private def box6980_11_gram75_run8 : Option (Grid 12) := box6980_11_gram75_run8Rows.map Grid.ofRows
private theorem box6980_11_gram75_run8_eq : (box6980_11_gram75_run0.bind (run row6980Orientation.signs 2 0x32103275)) = box6980_11_gram75_run8 := by decide +kernel

private theorem box6980_11_gram75_run : box6980_11_gram74_left.bind (run row6980Orientation.signs 10 0x3210327521755173715221707130705272515031) = box6980_11_gram75_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x3210327521755173715221707130705272515031 box6980_11_gram75_run0_eq (box6980_11_gram75_run8_eq)

def box6980_11_gram75 : Tree 12 := .close 10 0x3210327521755173715221707130705272515031
private theorem box6980_11_gram75_checked : box6980_11_gram75.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram74_left = true :=
  Tree.checkToFrom_close_eq box6980_11_gram75_run (by decide +kernel)

private def box6980_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram74_right.bind (run row6980Orientation.signs 4 0x1073715270525031))).map Grid.toRows)
private def box6980_11_gram76_run0 : Option (Grid 12) := box6980_11_gram76_run0Rows.map Grid.ofRows
private theorem box6980_11_gram76_run0_eq : (box6980_11_gram74_right.bind (run row6980Orientation.signs 4 0x1073715270525031)) = box6980_11_gram76_run0 := by decide +kernel

private theorem box6980_11_gram76_run : box6980_11_gram74_right.bind (run row6980Orientation.signs 4 0x1073715270525031) = box6980_11_gram76_run0 :=
  box6980_11_gram76_run0_eq

def box6980_11_gram76 : Tree 12 := .close 4 0x1073715270525031
private theorem box6980_11_gram76_checked : box6980_11_gram76.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram74_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram76_run (by decide +kernel)

def box6980_11_gram74 : Tree 12 := .split 0 0x0 1 5 (10956621574311) box6980_11_gram75 box6980_11_gram76
private theorem box6980_11_gram74_checked : box6980_11_gram74.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram73_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram74_run box6980_11_gram74_left_eq box6980_11_gram74_right_eq box6980_11_gram75_checked box6980_11_gram76_checked

private def box6980_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram73_right.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a17486735473507271527432725142314031827042303210))).map Grid.toRows)
private def box6980_11_gram77_run0 : Option (Grid 12) := box6980_11_gram77_run0Rows.map Grid.ofRows
private theorem box6980_11_gram77_run0_eq : (box6980_11_gram73_right.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a17486735473507271527432725142314031827042303210)) = box6980_11_gram77_run0 := by decide +kernel

private def box6980_11_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run0.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a174867354735072))).map Grid.toRows)
private def box6980_11_gram77_run8 : Option (Grid 12) := box6980_11_gram77_run8Rows.map Grid.ofRows
private theorem box6980_11_gram77_run8_eq : (box6980_11_gram77_run0.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a174867354735072)) = box6980_11_gram77_run8 := by decide +kernel

private def box6980_11_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run8.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a5717251605154312130))).map Grid.toRows)
private def box6980_11_gram77_run16 : Option (Grid 12) := box6980_11_gram77_run16Rows.map Grid.ofRows
private theorem box6980_11_gram77_run16_eq : (box6980_11_gram77_run8.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a5717251605154312130)) = box6980_11_gram77_run16 := by decide +kernel

private def box6980_11_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run16.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a17470637653745361535043))).map Grid.toRows)
private def box6980_11_gram77_run24 : Option (Grid 12) := box6980_11_gram77_run24Rows.map Grid.ofRows
private theorem box6980_11_gram77_run24_eq : (box6980_11_gram77_run16.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a17470637653745361535043)) = box6980_11_gram77_run24 := by decide +kernel

private def box6980_11_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run24.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b47021305310))).map Grid.toRows)
private def box6980_11_gram77_run32 : Option (Grid 12) := box6980_11_gram77_run32Rows.map Grid.ofRows
private theorem box6980_11_gram77_run32_eq : (box6980_11_gram77_run24.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b47021305310)) = box6980_11_gram77_run32 := by decide +kernel

private def box6980_11_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run32.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052))).map Grid.toRows)
private def box6980_11_gram77_run40 : Option (Grid 12) := box6980_11_gram77_run40Rows.map Grid.ofRows
private theorem box6980_11_gram77_run40_eq : (box6980_11_gram77_run32.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052)) = box6980_11_gram77_run40 := by decide +kernel

private def box6980_11_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run40.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa1747063))).map Grid.toRows)
private def box6980_11_gram77_run48 : Option (Grid 12) := box6980_11_gram77_run48Rows.map Grid.ofRows
private theorem box6980_11_gram77_run48_eq : (box6980_11_gram77_run40.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa1747063)) = box6980_11_gram77_run48 := by decide +kernel

private def box6980_11_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run48.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a6517251))).map Grid.toRows)
private def box6980_11_gram77_run56 : Option (Grid 12) := box6980_11_gram77_run56Rows.map Grid.ofRows
private theorem box6980_11_gram77_run56_eq : (box6980_11_gram77_run48.bind (run row6980Orientation.signs 8 0x54635461645165212170546064bab4767063765371526052a6517251)) = box6980_11_gram77_run56 := by decide +kernel

private def box6980_11_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram77_run56.bind (run row6980Orientation.signs 6 0x546354616451652121705460))).map Grid.toRows)
private def box6980_11_gram77_run64 : Option (Grid 12) := box6980_11_gram77_run64Rows.map Grid.ofRows
private theorem box6980_11_gram77_run64_eq : (box6980_11_gram77_run56.bind (run row6980Orientation.signs 6 0x546354616451652121705460)) = box6980_11_gram77_run64 := by decide +kernel

private theorem box6980_11_gram77_run : box6980_11_gram73_right.bind (run row6980Orientation.signs 70 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a17486735473507271527432725142314031827042303210) = box6980_11_gram77_run64 :=
  run_from_eq row6980Orientation.signs 8 62 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a17486735473507271527432725142314031827042303210 box6980_11_gram77_run0_eq (run_from_eq row6980Orientation.signs 8 54 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a174867354735072 box6980_11_gram77_run8_eq (run_from_eq row6980Orientation.signs 8 46 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a5717251605154312130 box6980_11_gram77_run16_eq (run_from_eq row6980Orientation.signs 8 38 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a17470637653745361535043 box6980_11_gram77_run24_eq (run_from_eq row6980Orientation.signs 8 30 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b47021305310 box6980_11_gram77_run32_eq (run_from_eq row6980Orientation.signs 8 22 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052 box6980_11_gram77_run40_eq (run_from_eq row6980Orientation.signs 8 14 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa1747063 box6980_11_gram77_run48_eq (run_from_eq row6980Orientation.signs 8 6 0x54635461645165212170546064bab4767063765371526052a6517251 box6980_11_gram77_run56_eq (box6980_11_gram77_run64_eq))))))))

def box6980_11_gram77 : Tree 12 := .close 70 0x54635461645165212170546064bab4767063765371526052a65172516521b47021706430531064baa174706376537453615350435072b06271526052a571a651725160516521b4702130531032103275a174706376537453615350435072b0627152a571725160515431213054105310b2863275a17486735473507271527432725142314031827042303210
private theorem box6980_11_gram77_checked : box6980_11_gram77.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram77_run (by decide +kernel)

def box6980_11_gram73 : Tree 12 := .split 55 0x2170327570638753765371527251427021705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072715272512170715272512170531074837063765350727152725121705310507270526052725150312170 3 4 (47566001092153) box6980_11_gram74 box6980_11_gram77
private theorem box6980_11_gram73_checked : box6980_11_gram73.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram73_run box6980_11_gram73_left_eq box6980_11_gram73_right_eq box6980_11_gram74_checked box6980_11_gram77_checked

def box6980_11_gram61 : Tree 12 := .split 2 0x42104031 1 5 (-4275702526738) box6980_11_gram62 box6980_11_gram73
private theorem box6980_11_gram61_checked : box6980_11_gram61.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box6980_11_gram61_run box6980_11_gram61_left_eq box6980_11_gram61_right_eq box6980_11_gram62_checked box6980_11_gram73_checked

private def box6980_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram60_right.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a1747483548354737063b06284314031762182702170))).map Grid.toRows)
private def box6980_11_gram78_run0 : Option (Grid 12) := box6980_11_gram78_run0Rows.map Grid.ofRows
private theorem box6980_11_gram78_run0_eq : (box6980_11_gram60_right.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a1747483548354737063b06284314031762182702170)) = box6980_11_gram78_run0 := by decide +kernel

private def box6980_11_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram78_run0.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a17474835483))).map Grid.toRows)
private def box6980_11_gram78_run8 : Option (Grid 12) := box6980_11_gram78_run8Rows.map Grid.ofRows
private theorem box6980_11_gram78_run8_eq : (box6980_11_gram78_run0.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a17474835483)) = box6980_11_gram78_run8 := by decide +kernel

private def box6980_11_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram78_run8.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351))).map Grid.toRows)
private def box6980_11_gram78_run16 : Option (Grid 12) := box6980_11_gram78_run16Rows.map Grid.ofRows
private theorem box6980_11_gram78_run16_eq : (box6980_11_gram78_run8.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351)) = box6980_11_gram78_run16 := by decide +kernel

private def box6980_11_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram78_run16.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4))).map Grid.toRows)
private def box6980_11_gram78_run24 : Option (Grid 12) := box6980_11_gram78_run24Rows.map Grid.ofRows
private theorem box6980_11_gram78_run24_eq : (box6980_11_gram78_run16.bind (run row6980Orientation.signs 8 0x64bab4766473765374537643a651645143516521b470b0a4)) = box6980_11_gram78_run24 := by decide +kernel

private def box6980_11_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_11_gram78_run24.bind (run row6980Orientation.signs 4 0x64bab47664737653))).map Grid.toRows)
private def box6980_11_gram78_run32 : Option (Grid 12) := box6980_11_gram78_run32Rows.map Grid.ofRows
private theorem box6980_11_gram78_run32_eq : (box6980_11_gram78_run24.bind (run row6980Orientation.signs 4 0x64bab47664737653)) = box6980_11_gram78_run32 := by decide +kernel

private theorem box6980_11_gram78_run : box6980_11_gram60_right.bind (run row6980Orientation.signs 36 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a1747483548354737063b06284314031762182702170) = box6980_11_gram78_run32 :=
  run_from_eq row6980Orientation.signs 8 28 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a1747483548354737063b06284314031762182702170 box6980_11_gram78_run0_eq (run_from_eq row6980Orientation.signs 8 20 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a17474835483 box6980_11_gram78_run8_eq (run_from_eq row6980Orientation.signs 8 12 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351 box6980_11_gram78_run16_eq (run_from_eq row6980Orientation.signs 8 4 0x64bab4766473765374537643a651645143516521b470b0a4 box6980_11_gram78_run24_eq (box6980_11_gram78_run32_eq))))

def box6980_11_gram78 : Tree 12 := .close 36 0x64bab4766473765374537643a651645143516521b470b0a4a5745374a074547374535143b0624351a0415431b4707430b286a1747483548354737063b06284314031762182702170
private theorem box6980_11_gram78_checked : box6980_11_gram78.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box6980_11_gram78_run (by decide +kernel)

def box6980_11_gram60 : Tree 12 := .split 22 0xb286728560838673816370637621827021707285867387538270538772858270728582708265706387536521 3 4 (69636031779208) box6980_11_gram61 box6980_11_gram78
theorem box6980_11_gram60_checked : box6980_11_gram60.checkToFrom row6980Orientation.signs (fun _ => false) box6980_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box6980_11_gram60_run box6980_11_gram60_left_eq box6980_11_gram60_right_eq box6980_11_gram61_checked box6980_11_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
