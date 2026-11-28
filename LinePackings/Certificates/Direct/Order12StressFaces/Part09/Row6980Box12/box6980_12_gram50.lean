module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box12.Bounds

/-! # Gram checks for row 6980 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram26_right.bind (run row6980Orientation.signs 8 0xb062b286b152326182704270b586b3867063615376517251))).map Grid.toRows)
private def box6980_12_gram50_run0 : Option (Grid 12) := box6980_12_gram50_run0Rows.map Grid.ofRows
private theorem box6980_12_gram50_run0_eq : (box6980_12_gram26_right.bind (run row6980Orientation.signs 8 0xb062b286b152326182704270b586b3867063615376517251)) = box6980_12_gram50_run0 := by decide +kernel

private def box6980_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram50_run0.bind (run row6980Orientation.signs 4 0xb062b286b1523261))).map Grid.toRows)
private def box6980_12_gram50_run8 : Option (Grid 12) := box6980_12_gram50_run8Rows.map Grid.ofRows
private theorem box6980_12_gram50_run8_eq : (box6980_12_gram50_run0.bind (run row6980Orientation.signs 4 0xb062b286b1523261)) = box6980_12_gram50_run8 := by decide +kernel

private theorem box6980_12_gram50_run : box6980_12_gram26_right.bind (run row6980Orientation.signs 12 0xb062b286b152326182704270b586b3867063615376517251) = box6980_12_gram50_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0xb062b286b152326182704270b586b3867063615376517251 box6980_12_gram50_run0_eq (box6980_12_gram50_run8_eq)

private def box6980_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram50_run8 0 0 3 4 (48406508664365) false).map Grid.toRows)
private def box6980_12_gram50_left : Option (Grid 12) := box6980_12_gram50_leftRows.map Grid.ofRows
private theorem box6980_12_gram50_left_eq : splitChild? row6980Orientation.signs box6980_12_gram50_run8 0 0 3 4 (48406508664365) false = box6980_12_gram50_left := by decide +kernel

private def box6980_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram50_run8 0 0 3 4 (48406508664365) true).map Grid.toRows)
private def box6980_12_gram50_right : Option (Grid 12) := box6980_12_gram50_rightRows.map Grid.ofRows
private theorem box6980_12_gram50_right_eq : splitChild? row6980Orientation.signs box6980_12_gram50_run8 0 0 3 4 (48406508664365) true = box6980_12_gram50_right := by decide +kernel

private def box6980_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram50_left.bind (run row6980Orientation.signs 2 0x54314031))).map Grid.toRows)
private def box6980_12_gram51_run0 : Option (Grid 12) := box6980_12_gram51_run0Rows.map Grid.ofRows
private theorem box6980_12_gram51_run0_eq : (box6980_12_gram50_left.bind (run row6980Orientation.signs 2 0x54314031)) = box6980_12_gram51_run0 := by decide +kernel

private theorem box6980_12_gram51_run : box6980_12_gram50_left.bind (run row6980Orientation.signs 2 0x54314031) = box6980_12_gram51_run0 :=
  box6980_12_gram51_run0_eq

private def box6980_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram51_run0 0 0 3 5 (-90264767596414) false).map Grid.toRows)
private def box6980_12_gram51_left : Option (Grid 12) := box6980_12_gram51_leftRows.map Grid.ofRows
private theorem box6980_12_gram51_left_eq : splitChild? row6980Orientation.signs box6980_12_gram51_run0 0 0 3 5 (-90264767596414) false = box6980_12_gram51_left := by decide +kernel

private def box6980_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram51_run0 0 0 3 5 (-90264767596414) true).map Grid.toRows)
private def box6980_12_gram51_right : Option (Grid 12) := box6980_12_gram51_rightRows.map Grid.ofRows
private theorem box6980_12_gram51_right_eq : splitChild? row6980Orientation.signs box6980_12_gram51_run0 0 0 3 5 (-90264767596414) true = box6980_12_gram51_right := by decide +kernel

private def box6980_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram51_left.bind (run row6980Orientation.signs 8 0x60525061605150316153506253616531603151636153))).map Grid.toRows)
private def box6980_12_gram52_run0 : Option (Grid 12) := box6980_12_gram52_run0Rows.map Grid.ofRows
private theorem box6980_12_gram52_run0_eq : (box6980_12_gram51_left.bind (run row6980Orientation.signs 8 0x60525061605150316153506253616531603151636153)) = box6980_12_gram52_run0 := by decide +kernel

private def box6980_12_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram52_run0.bind (run row6980Orientation.signs 3 0x605250616051))).map Grid.toRows)
private def box6980_12_gram52_run8 : Option (Grid 12) := box6980_12_gram52_run8Rows.map Grid.ofRows
private theorem box6980_12_gram52_run8_eq : (box6980_12_gram52_run0.bind (run row6980Orientation.signs 3 0x605250616051)) = box6980_12_gram52_run8 := by decide +kernel

private theorem box6980_12_gram52_run : box6980_12_gram51_left.bind (run row6980Orientation.signs 11 0x60525061605150316153506253616531603151636153) = box6980_12_gram52_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x60525061605150316153506253616531603151636153 box6980_12_gram52_run0_eq (box6980_12_gram52_run8_eq)

def box6980_12_gram52 : Tree 12 := .close 11 0x60525061605150316153506253616531603151636153
private theorem box6980_12_gram52_checked : box6980_12_gram52.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram52_run (by decide +kernel)

private def box6980_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram51_right.bind (run row6980Orientation.signs 8 0x7152217072512170716370638753765371536153))).map Grid.toRows)
private def box6980_12_gram53_run0 : Option (Grid 12) := box6980_12_gram53_run0Rows.map Grid.ofRows
private theorem box6980_12_gram53_run0_eq : (box6980_12_gram51_right.bind (run row6980Orientation.signs 8 0x7152217072512170716370638753765371536153)) = box6980_12_gram53_run0 := by decide +kernel

private def box6980_12_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram53_run0.bind (run row6980Orientation.signs 2 0x71522170))).map Grid.toRows)
private def box6980_12_gram53_run8 : Option (Grid 12) := box6980_12_gram53_run8Rows.map Grid.ofRows
private theorem box6980_12_gram53_run8_eq : (box6980_12_gram53_run0.bind (run row6980Orientation.signs 2 0x71522170)) = box6980_12_gram53_run8 := by decide +kernel

private theorem box6980_12_gram53_run : box6980_12_gram51_right.bind (run row6980Orientation.signs 10 0x7152217072512170716370638753765371536153) = box6980_12_gram53_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x7152217072512170716370638753765371536153 box6980_12_gram53_run0_eq (box6980_12_gram53_run8_eq)

private def box6980_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram53_run8 0 0 1 5 (2470269322388) false).map Grid.toRows)
private def box6980_12_gram53_left : Option (Grid 12) := box6980_12_gram53_leftRows.map Grid.ofRows
private theorem box6980_12_gram53_left_eq : splitChild? row6980Orientation.signs box6980_12_gram53_run8 0 0 1 5 (2470269322388) false = box6980_12_gram53_left := by decide +kernel

private def box6980_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram53_run8 0 0 1 5 (2470269322388) true).map Grid.toRows)
private def box6980_12_gram53_right : Option (Grid 12) := box6980_12_gram53_rightRows.map Grid.ofRows
private theorem box6980_12_gram53_right_eq : splitChild? row6980Orientation.signs box6980_12_gram53_run8 0 0 1 5 (2470269322388) true = box6980_12_gram53_right := by decide +kernel

private def box6980_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram53_left.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170b3767063765381536052725150316521))).map Grid.toRows)
private def box6980_12_gram54_run0 : Option (Grid 12) := box6980_12_gram54_run0Rows.map Grid.ofRows
private theorem box6980_12_gram54_run0_eq : (box6980_12_gram53_left.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170b3767063765381536052725150316521)) = box6980_12_gram54_run0 := by decide +kernel

private def box6980_12_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_run0.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170))).map Grid.toRows)
private def box6980_12_gram54_run8 : Option (Grid 12) := box6980_12_gram54_run8Rows.map Grid.ofRows
private theorem box6980_12_gram54_run8_eq : (box6980_12_gram54_run0.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170)) = box6980_12_gram54_run8 := by decide +kernel

private def box6980_12_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_run8.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b2868673716370637152765172512170715272518270217071527251))).map Grid.toRows)
private def box6980_12_gram54_run16 : Option (Grid 12) := box6980_12_gram54_run16Rows.map Grid.ofRows
private theorem box6980_12_gram54_run16_eq : (box6980_12_gram54_run8.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b2868673716370637152765172512170715272518270217071527251)) = box6980_12_gram54_run16 := by decide +kernel

private def box6980_12_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_run16.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b28686737163706371527651))).map Grid.toRows)
private def box6980_12_gram54_run24 : Option (Grid 12) := box6980_12_gram54_run24Rows.map Grid.ofRows
private theorem box6980_12_gram54_run24_eq : (box6980_12_gram54_run16.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b28686737163706371527651)) = box6980_12_gram54_run24 := by decide +kernel

private def box6980_12_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_run24.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a174716370637152765172517431))).map Grid.toRows)
private def box6980_12_gram54_run32 : Option (Grid 12) := box6980_12_gram54_run32Rows.map Grid.ofRows
private theorem box6980_12_gram54_run32_eq : (box6980_12_gram54_run24.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a57176517251743165212170a174716370637152765172517431)) = box6980_12_gram54_run32 := by decide +kernel

private def box6980_12_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_run32.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a5717651725174316521))).map Grid.toRows)
private def box6980_12_gram54_run40 : Option (Grid 12) := box6980_12_gram54_run40Rows.map Grid.ofRows
private theorem box6980_12_gram54_run40_eq : (box6980_12_gram54_run32.bind (run row6980Orientation.signs 8 0x3275b365a17471637063b5627152a5717651725174316521)) = box6980_12_gram54_run40 := by decide +kernel

private def box6980_12_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_run40.bind (run row6980Orientation.signs 4 0x3275b365a1747163))).map Grid.toRows)
private def box6980_12_gram54_run48 : Option (Grid 12) := box6980_12_gram54_run48Rows.map Grid.ofRows
private theorem box6980_12_gram54_run48_eq : (box6980_12_gram54_run40.bind (run row6980Orientation.signs 4 0x3275b365a1747163)) = box6980_12_gram54_run48 := by decide +kernel

private theorem box6980_12_gram54_run : box6980_12_gram53_left.bind (run row6980Orientation.signs 52 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170b3767063765381536052725150316521) = box6980_12_gram54_run48 :=
  run_from_eq row6980Orientation.signs 8 44 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170b3767063765381536052725150316521 box6980_12_gram54_run0_eq (run_from_eq row6980Orientation.signs 8 36 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170 box6980_12_gram54_run8_eq (run_from_eq row6980Orientation.signs 8 28 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b2868673716370637152765172512170715272518270217071527251 box6980_12_gram54_run16_eq (run_from_eq row6980Orientation.signs 8 20 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b28686737163706371527651 box6980_12_gram54_run24_eq (run_from_eq row6980Orientation.signs 8 12 0x3275b365a17471637063b5627152a57176517251743165212170a174716370637152765172517431 box6980_12_gram54_run32_eq (run_from_eq row6980Orientation.signs 8 4 0x3275b365a17471637063b5627152a5717651725174316521 box6980_12_gram54_run40_eq (box6980_12_gram54_run48_eq))))))

private def box6980_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram54_run48 0 0 3 4 (37497335074411) false).map Grid.toRows)
private def box6980_12_gram54_left : Option (Grid 12) := box6980_12_gram54_leftRows.map Grid.ofRows
private theorem box6980_12_gram54_left_eq : splitChild? row6980Orientation.signs box6980_12_gram54_run48 0 0 3 4 (37497335074411) false = box6980_12_gram54_left := by decide +kernel

private def box6980_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram54_run48 0 0 3 4 (37497335074411) true).map Grid.toRows)
private def box6980_12_gram54_right : Option (Grid 12) := box6980_12_gram54_rightRows.map Grid.ofRows
private theorem box6980_12_gram54_right_eq : splitChild? row6980Orientation.signs box6980_12_gram54_run48 0 0 3 4 (37497335074411) true = box6980_12_gram54_right := by decide +kernel

private def box6980_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_left.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a65176517251425132517431543140316521827021704230))).map Grid.toRows)
private def box6980_12_gram55_run0 : Option (Grid 12) := box6980_12_gram55_run0Rows.map Grid.ofRows
private theorem box6980_12_gram55_run0_eq : (box6980_12_gram54_left.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a65176517251425132517431543140316521827021704230)) = box6980_12_gram55_run0 := by decide +kernel

private def box6980_12_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run0.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a651765172514251))).map Grid.toRows)
private def box6980_12_gram55_run8 : Option (Grid 12) := box6980_12_gram55_run8Rows.map Grid.ofRows
private theorem box6980_12_gram55_run8_eq : (box6980_12_gram55_run0.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a651765172514251)) = box6980_12_gram55_run8 := by decide +kernel

private def box6980_12_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run8.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143))).map Grid.toRows)
private def box6980_12_gram55_run16 : Option (Grid 12) := box6980_12_gram55_run16Rows.map Grid.ofRows
private theorem box6980_12_gram55_run16_eq : (box6980_12_gram55_run8.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143)) = box6980_12_gram55_run16 := by decide +kernel

private def box6980_12_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run16.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165))).map Grid.toRows)
private def box6980_12_gram55_run24 : Option (Grid 12) := box6980_12_gram55_run24Rows.map Grid.ofRows
private theorem box6980_12_gram55_run24_eq : (box6980_12_gram55_run16.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165)) = box6980_12_gram55_run24 := by decide +kernel

private def box6980_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run24.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a6517651725132516521))).map Grid.toRows)
private def box6980_12_gram55_run32 : Option (Grid 12) := box6980_12_gram55_run32Rows.map Grid.ofRows
private theorem box6980_12_gram55_run32_eq : (box6980_12_gram55_run24.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a6517651725132516521)) = box6980_12_gram55_run32 := by decide +kernel

private def box6980_12_gram55_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run32.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152))).map Grid.toRows)
private def box6980_12_gram55_run40 : Option (Grid 12) := box6980_12_gram55_run40Rows.map Grid.ofRows
private theorem box6980_12_gram55_run40_eq : (box6980_12_gram55_run32.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152)) = box6980_12_gram55_run40 := by decide +kernel

private def box6980_12_gram55_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run40.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521))).map Grid.toRows)
private def box6980_12_gram55_run48 : Option (Grid 12) := box6980_12_gram55_run48Rows.map Grid.ofRows
private theorem box6980_12_gram55_run48_eq : (box6980_12_gram55_run40.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521)) = box6980_12_gram55_run48 := by decide +kernel

private def box6980_12_gram55_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run48.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b6327574637163))).map Grid.toRows)
private def box6980_12_gram55_run56 : Option (Grid 12) := box6980_12_gram55_run56Rows.map Grid.ofRows
private theorem box6980_12_gram55_run56_eq : (box6980_12_gram55_run48.bind (run row6980Orientation.signs 8 0x74a2a251725174212170423042a7a2b6327574637163)) = box6980_12_gram55_run56 := by decide +kernel

private def box6980_12_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram55_run56.bind (run row6980Orientation.signs 3 0x74a2a2517251))).map Grid.toRows)
private def box6980_12_gram55_run64 : Option (Grid 12) := box6980_12_gram55_run64Rows.map Grid.ofRows
private theorem box6980_12_gram55_run64_eq : (box6980_12_gram55_run56.bind (run row6980Orientation.signs 3 0x74a2a2517251)) = box6980_12_gram55_run64 := by decide +kernel

private theorem box6980_12_gram55_run : box6980_12_gram54_left.bind (run row6980Orientation.signs 67 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a65176517251425132517431543140316521827021704230) = box6980_12_gram55_run64 :=
  run_from_eq row6980Orientation.signs 8 59 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a65176517251425132517431543140316521827021704230 box6980_12_gram55_run0_eq (run_from_eq row6980Orientation.signs 8 51 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a651765172514251 box6980_12_gram55_run8_eq (run_from_eq row6980Orientation.signs 8 43 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143 box6980_12_gram55_run16_eq (run_from_eq row6980Orientation.signs 8 35 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165 box6980_12_gram55_run24_eq (run_from_eq row6980Orientation.signs 8 27 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a6517651725132516521 box6980_12_gram55_run32_eq (run_from_eq row6980Orientation.signs 8 19 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152 box6980_12_gram55_run40_eq (run_from_eq row6980Orientation.signs 8 11 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521 box6980_12_gram55_run48_eq (run_from_eq row6980Orientation.signs 8 3 0x74a2a251725174212170423042a7a2b6327574637163 box6980_12_gram55_run56_eq (box6980_12_gram55_run64_eq))))))))

def box6980_12_gram55 : Tree 12 := .close 67 0x74a2a251725174212170423042a7a2b632757463716370637653b2437152a651765172516521217064bab365a1747463716370637152b432b5a1a571a651765172513251652121706430423064bab2863275b365b165b194a174748386737163706376539143b5627152b432a571a65176517251425132517431543140316521827021704230
private theorem box6980_12_gram55_checked : box6980_12_gram55.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram54_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram55_run (by decide +kernel)

private def box6980_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram54_right.bind (run row6980Orientation.signs 8 0x6541546064bab4655483b432a6516451425132518431403164304230))).map Grid.toRows)
private def box6980_12_gram56_run0 : Option (Grid 12) := box6980_12_gram56_run0Rows.map Grid.ofRows
private theorem box6980_12_gram56_run0_eq : (box6980_12_gram54_right.bind (run row6980Orientation.signs 8 0x6541546064bab4655483b432a6516451425132518431403164304230)) = box6980_12_gram56_run0 := by decide +kernel

private def box6980_12_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram56_run0.bind (run row6980Orientation.signs 6 0x6541546064bab4655483b432))).map Grid.toRows)
private def box6980_12_gram56_run8 : Option (Grid 12) := box6980_12_gram56_run8Rows.map Grid.ofRows
private theorem box6980_12_gram56_run8_eq : (box6980_12_gram56_run0.bind (run row6980Orientation.signs 6 0x6541546064bab4655483b432)) = box6980_12_gram56_run8 := by decide +kernel

private theorem box6980_12_gram56_run : box6980_12_gram54_right.bind (run row6980Orientation.signs 14 0x6541546064bab4655483b432a6516451425132518431403164304230) = box6980_12_gram56_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x6541546064bab4655483b432a6516451425132518431403164304230 box6980_12_gram56_run0_eq (box6980_12_gram56_run8_eq)

def box6980_12_gram56 : Tree 12 := .close 14 0x6541546064bab4655483b432a6516451425132518431403164304230
private theorem box6980_12_gram56_checked : box6980_12_gram56.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram54_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram56_run (by decide +kernel)

def box6980_12_gram54 : Tree 12 := .split 52 0x3275b365a17471637063b5627152a57176517251743165212170a1747163706371527651725174312170b586b286867371637063715276517251217071527251827021707152725121707152725121707483715284312170b3767063765381536052725150316521 3 4 (37497335074411) box6980_12_gram55 box6980_12_gram56
private theorem box6980_12_gram54_checked : box6980_12_gram54.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram53_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram54_run box6980_12_gram54_left_eq box6980_12_gram54_right_eq box6980_12_gram55_checked box6980_12_gram56_checked

private def box6980_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram53_right.bind (run row6980Orientation.signs 8 0x62102175716361536152605272516051503165212170))).map Grid.toRows)
private def box6980_12_gram57_run0 : Option (Grid 12) := box6980_12_gram57_run0Rows.map Grid.ofRows
private theorem box6980_12_gram57_run0_eq : (box6980_12_gram53_right.bind (run row6980Orientation.signs 8 0x62102175716361536152605272516051503165212170)) = box6980_12_gram57_run0 := by decide +kernel

private def box6980_12_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram57_run0.bind (run row6980Orientation.signs 3 0x621021757163))).map Grid.toRows)
private def box6980_12_gram57_run8 : Option (Grid 12) := box6980_12_gram57_run8Rows.map Grid.ofRows
private theorem box6980_12_gram57_run8_eq : (box6980_12_gram57_run0.bind (run row6980Orientation.signs 3 0x621021757163)) = box6980_12_gram57_run8 := by decide +kernel

private theorem box6980_12_gram57_run : box6980_12_gram53_right.bind (run row6980Orientation.signs 11 0x62102175716361536152605272516051503165212170) = box6980_12_gram57_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x62102175716361536152605272516051503165212170 box6980_12_gram57_run0_eq (box6980_12_gram57_run8_eq)

def box6980_12_gram57 : Tree 12 := .close 11 0x62102175716361536152605272516051503165212170
private theorem box6980_12_gram57_checked : box6980_12_gram57.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram57_run (by decide +kernel)

def box6980_12_gram53 : Tree 12 := .split 10 0x7152217072512170716370638753765371536153 1 5 (2470269322388) box6980_12_gram54 box6980_12_gram57
private theorem box6980_12_gram53_checked : box6980_12_gram53.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram51_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram53_run box6980_12_gram53_left_eq box6980_12_gram53_right_eq box6980_12_gram54_checked box6980_12_gram57_checked

def box6980_12_gram51 : Tree 12 := .split 2 0x54314031 3 5 (-90264767596414) box6980_12_gram52 box6980_12_gram53
private theorem box6980_12_gram51_checked : box6980_12_gram51.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box6980_12_gram51_run box6980_12_gram51_left_eq box6980_12_gram51_right_eq box6980_12_gram52_checked box6980_12_gram53_checked

private def box6980_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram50_right.bind (run row6980Orientation.signs 7 0xa1745421b4707430423140314230))).map Grid.toRows)
private def box6980_12_gram58_run0 : Option (Grid 12) := box6980_12_gram58_run0Rows.map Grid.ofRows
private theorem box6980_12_gram58_run0_eq : (box6980_12_gram50_right.bind (run row6980Orientation.signs 7 0xa1745421b4707430423140314230)) = box6980_12_gram58_run0 := by decide +kernel

private theorem box6980_12_gram58_run : box6980_12_gram50_right.bind (run row6980Orientation.signs 7 0xa1745421b4707430423140314230) = box6980_12_gram58_run0 :=
  box6980_12_gram58_run0_eq

private def box6980_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram58_run0 0 0 3 5 (-90264767596414) false).map Grid.toRows)
private def box6980_12_gram58_left : Option (Grid 12) := box6980_12_gram58_leftRows.map Grid.ofRows
private theorem box6980_12_gram58_left_eq : splitChild? row6980Orientation.signs box6980_12_gram58_run0 0 0 3 5 (-90264767596414) false = box6980_12_gram58_left := by decide +kernel

private def box6980_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_12_gram58_run0 0 0 3 5 (-90264767596414) true).map Grid.toRows)
private def box6980_12_gram58_right : Option (Grid 12) := box6980_12_gram58_rightRows.map Grid.ofRows
private theorem box6980_12_gram58_right_eq : splitChild? row6980Orientation.signs box6980_12_gram58_run0 0 0 3 5 (-90264767596414) true = box6980_12_gram58_right := by decide +kernel

private def box6980_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram58_left.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163875376536153b562a651645165315431))).map Grid.toRows)
private def box6980_12_gram59_run0 : Option (Grid 12) := box6980_12_gram59_run0Rows.map Grid.ofRows
private theorem box6980_12_gram59_run0_eq : (box6980_12_gram58_left.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163875376536153b562a651645165315431)) = box6980_12_gram59_run0 := by decide +kernel

private def box6980_12_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram59_run0.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163))).map Grid.toRows)
private def box6980_12_gram59_run8 : Option (Grid 12) := box6980_12_gram59_run8Rows.map Grid.ofRows
private theorem box6980_12_gram59_run8_eq : (box6980_12_gram59_run0.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163)) = box6980_12_gram59_run8 := by decide +kernel

private def box6980_12_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram59_run8.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9))).map Grid.toRows)
private def box6980_12_gram59_run16 : Option (Grid 12) := box6980_12_gram59_run16Rows.map Grid.ofRows
private theorem box6980_12_gram59_run16_eq : (box6980_12_gram59_run8.bind (run row6980Orientation.signs 8 0x51b4b564b1545483b562b5a1a571536164516531543184b9)) = box6980_12_gram59_run16 := by decide +kernel

private def box6980_12_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram59_run16.bind (run row6980Orientation.signs 4 0x51b4b564b1545483))).map Grid.toRows)
private def box6980_12_gram59_run24 : Option (Grid 12) := box6980_12_gram59_run24Rows.map Grid.ofRows
private theorem box6980_12_gram59_run24_eq : (box6980_12_gram59_run16.bind (run row6980Orientation.signs 4 0x51b4b564b1545483)) = box6980_12_gram59_run24 := by decide +kernel

private theorem box6980_12_gram59_run : box6980_12_gram58_left.bind (run row6980Orientation.signs 28 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163875376536153b562a651645165315431) = box6980_12_gram59_run24 :=
  run_from_eq row6980Orientation.signs 8 20 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163875376536153b562a651645165315431 box6980_12_gram59_run0_eq (run_from_eq row6980Orientation.signs 8 12 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163 box6980_12_gram59_run8_eq (run_from_eq row6980Orientation.signs 8 4 0x51b4b564b1545483b562b5a1a571536164516531543184b9 box6980_12_gram59_run16_eq (box6980_12_gram59_run24_eq)))

def box6980_12_gram59 : Tree 12 := .close 28 0x51b4b564b1545483b562b5a1a571536164516531543184b9a176b465b165a1747183b87371635163875376536153b562a651645165315431
private theorem box6980_12_gram59_checked : box6980_12_gram59.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram58_left = true :=
  Tree.checkToFrom_close_eq box6980_12_gram59_run (by decide +kernel)

private def box6980_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram58_right.bind (run row6980Orientation.signs 8 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574a1747163706376537453715361535431))).map Grid.toRows)
private def box6980_12_gram60_run0 : Option (Grid 12) := box6980_12_gram60_run0Rows.map Grid.ofRows
private theorem box6980_12_gram60_run0_eq : (box6980_12_gram58_right.bind (run row6980Orientation.signs 8 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574a1747163706376537453715361535431)) = box6980_12_gram60_run0 := by decide +kernel

private def box6980_12_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram60_run0.bind (run row6980Orientation.signs 8 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574))).map Grid.toRows)
private def box6980_12_gram60_run8 : Option (Grid 12) := box6980_12_gram60_run8Rows.map Grid.ofRows
private theorem box6980_12_gram60_run8_eq : (box6980_12_gram60_run0.bind (run row6980Orientation.signs 8 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574)) = box6980_12_gram60_run8 := by decide +kernel

private def box6980_12_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram60_run8.bind (run row6980Orientation.signs 8 0x6043436164bab4767653a65164516521b470))).map Grid.toRows)
private def box6980_12_gram60_run16 : Option (Grid 12) := box6980_12_gram60_run16Rows.map Grid.ofRows
private theorem box6980_12_gram60_run16_eq : (box6980_12_gram60_run8.bind (run row6980Orientation.signs 8 0x6043436164bab4767653a65164516521b470)) = box6980_12_gram60_run16 := by decide +kernel

private def box6980_12_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_12_gram60_run16.bind (run row6980Orientation.signs 1 0x6043))).map Grid.toRows)
private def box6980_12_gram60_run24 : Option (Grid 12) := box6980_12_gram60_run24Rows.map Grid.ofRows
private theorem box6980_12_gram60_run24_eq : (box6980_12_gram60_run16.bind (run row6980Orientation.signs 1 0x6043)) = box6980_12_gram60_run24 := by decide +kernel

private theorem box6980_12_gram60_run : box6980_12_gram58_right.bind (run row6980Orientation.signs 25 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574a1747163706376537453715361535431) = box6980_12_gram60_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574a1747163706376537453715361535431 box6980_12_gram60_run0_eq (run_from_eq row6980Orientation.signs 8 9 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574 box6980_12_gram60_run8_eq (run_from_eq row6980Orientation.signs 8 1 0x6043436164bab4767653a65164516521b470 box6980_12_gram60_run16_eq (box6980_12_gram60_run24_eq)))

def box6980_12_gram60 : Tree 12 := .close 25 0x6043436164bab4767653a65164516521b470217064baa571a651725165212170a574a1747163706376537453715361535431
private theorem box6980_12_gram60_checked : box6980_12_gram60.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram58_right = true :=
  Tree.checkToFrom_close_eq box6980_12_gram60_run (by decide +kernel)

def box6980_12_gram58 : Tree 12 := .split 7 0xa1745421b4707430423140314230 3 5 (-90264767596414) box6980_12_gram59 box6980_12_gram60
private theorem box6980_12_gram58_checked : box6980_12_gram58.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram50_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram58_run box6980_12_gram58_left_eq box6980_12_gram58_right_eq box6980_12_gram59_checked box6980_12_gram60_checked

def box6980_12_gram50 : Tree 12 := .split 12 0xb062b286b152326182704270b586b3867063615376517251 3 4 (48406508664365) box6980_12_gram51 box6980_12_gram58
theorem box6980_12_gram50_checked : box6980_12_gram50.checkToFrom row6980Orientation.signs (fun _ => false) box6980_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box6980_12_gram50_run box6980_12_gram50_left_eq box6980_12_gram50_right_eq box6980_12_gram51_checked box6980_12_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
