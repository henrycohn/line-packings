module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box14.Bounds

/-! # Gram checks for row 6980 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram36_right.bind (run row6980Orientation.signs 8 0xb0626521b286b15282702170b5867063615376515031))).map Grid.toRows)
private def box6980_14_gram60_run0 : Option (Grid 12) := box6980_14_gram60_run0Rows.map Grid.ofRows
private theorem box6980_14_gram60_run0_eq : (box6980_14_gram36_right.bind (run row6980Orientation.signs 8 0xb0626521b286b15282702170b5867063615376515031)) = box6980_14_gram60_run0 := by decide +kernel

private def box6980_14_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram60_run0.bind (run row6980Orientation.signs 3 0xb0626521b286))).map Grid.toRows)
private def box6980_14_gram60_run8 : Option (Grid 12) := box6980_14_gram60_run8Rows.map Grid.ofRows
private theorem box6980_14_gram60_run8_eq : (box6980_14_gram60_run0.bind (run row6980Orientation.signs 3 0xb0626521b286)) = box6980_14_gram60_run8 := by decide +kernel

private theorem box6980_14_gram60_run : box6980_14_gram36_right.bind (run row6980Orientation.signs 11 0xb0626521b286b15282702170b5867063615376515031) = box6980_14_gram60_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0xb0626521b286b15282702170b5867063615376515031 box6980_14_gram60_run0_eq (box6980_14_gram60_run8_eq)

private def box6980_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram60_run8 0 0 3 4 (50087657905741) false).map Grid.toRows)
private def box6980_14_gram60_left : Option (Grid 12) := box6980_14_gram60_leftRows.map Grid.ofRows
private theorem box6980_14_gram60_left_eq : splitChild? row6980Orientation.signs box6980_14_gram60_run8 0 0 3 4 (50087657905741) false = box6980_14_gram60_left := by decide +kernel

private def box6980_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram60_run8 0 0 3 4 (50087657905741) true).map Grid.toRows)
private def box6980_14_gram60_right : Option (Grid 12) := box6980_14_gram60_rightRows.map Grid.ofRows
private theorem box6980_14_gram60_right_eq : splitChild? row6980Orientation.signs box6980_14_gram60_run8 0 0 3 4 (50087657905741) true = box6980_14_gram60_right := by decide +kernel

private def box6980_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram60_left.bind (run row6980Orientation.signs 2 0x54314031))).map Grid.toRows)
private def box6980_14_gram61_run0 : Option (Grid 12) := box6980_14_gram61_run0Rows.map Grid.ofRows
private theorem box6980_14_gram61_run0_eq : (box6980_14_gram60_left.bind (run row6980Orientation.signs 2 0x54314031)) = box6980_14_gram61_run0 := by decide +kernel

private theorem box6980_14_gram61_run : box6980_14_gram60_left.bind (run row6980Orientation.signs 2 0x54314031) = box6980_14_gram61_run0 :=
  box6980_14_gram61_run0_eq

private def box6980_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram61_run0 0 0 3 5 (-89440507222958) false).map Grid.toRows)
private def box6980_14_gram61_left : Option (Grid 12) := box6980_14_gram61_leftRows.map Grid.ofRows
private theorem box6980_14_gram61_left_eq : splitChild? row6980Orientation.signs box6980_14_gram61_run0 0 0 3 5 (-89440507222958) false = box6980_14_gram61_left := by decide +kernel

private def box6980_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram61_run0 0 0 3 5 (-89440507222958) true).map Grid.toRows)
private def box6980_14_gram61_right : Option (Grid 12) := box6980_14_gram61_rightRows.map Grid.ofRows
private theorem box6980_14_gram61_right_eq : splitChild? row6980Orientation.signs box6980_14_gram61_run0 0 0 3 5 (-89440507222958) true = box6980_14_gram61_right := by decide +kernel

private def box6980_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram61_left.bind (run row6980Orientation.signs 8 0x60525061605150316153506253616531603151636153))).map Grid.toRows)
private def box6980_14_gram62_run0 : Option (Grid 12) := box6980_14_gram62_run0Rows.map Grid.ofRows
private theorem box6980_14_gram62_run0_eq : (box6980_14_gram61_left.bind (run row6980Orientation.signs 8 0x60525061605150316153506253616531603151636153)) = box6980_14_gram62_run0 := by decide +kernel

private def box6980_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram62_run0.bind (run row6980Orientation.signs 3 0x605250616051))).map Grid.toRows)
private def box6980_14_gram62_run8 : Option (Grid 12) := box6980_14_gram62_run8Rows.map Grid.ofRows
private theorem box6980_14_gram62_run8_eq : (box6980_14_gram62_run0.bind (run row6980Orientation.signs 3 0x605250616051)) = box6980_14_gram62_run8 := by decide +kernel

private theorem box6980_14_gram62_run : box6980_14_gram61_left.bind (run row6980Orientation.signs 11 0x60525061605150316153506253616531603151636153) = box6980_14_gram62_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x60525061605150316153506253616531603151636153 box6980_14_gram62_run0_eq (box6980_14_gram62_run8_eq)

def box6980_14_gram62 : Tree 12 := .close 11 0x60525061605150316153506253616531603151636153
private theorem box6980_14_gram62_checked : box6980_14_gram62.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram62_run (by decide +kernel)

private def box6980_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram61_right.bind (run row6980Orientation.signs 8 0x72517152217071527251217071527251217071527251217072512170b5868673716370638753765371536153))).map Grid.toRows)
private def box6980_14_gram63_run0 : Option (Grid 12) := box6980_14_gram63_run0Rows.map Grid.ofRows
private theorem box6980_14_gram63_run0_eq : (box6980_14_gram61_right.bind (run row6980Orientation.signs 8 0x72517152217071527251217071527251217071527251217072512170b5868673716370638753765371536153)) = box6980_14_gram63_run0 := by decide +kernel

private def box6980_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram63_run0.bind (run row6980Orientation.signs 8 0x72517152217071527251217071527251217071527251217072512170))).map Grid.toRows)
private def box6980_14_gram63_run8 : Option (Grid 12) := box6980_14_gram63_run8Rows.map Grid.ofRows
private theorem box6980_14_gram63_run8_eq : (box6980_14_gram63_run0.bind (run row6980Orientation.signs 8 0x72517152217071527251217071527251217071527251217072512170)) = box6980_14_gram63_run8 := by decide +kernel

private def box6980_14_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram63_run8.bind (run row6980Orientation.signs 6 0x725171522170715272512170))).map Grid.toRows)
private def box6980_14_gram63_run16 : Option (Grid 12) := box6980_14_gram63_run16Rows.map Grid.ofRows
private theorem box6980_14_gram63_run16_eq : (box6980_14_gram63_run8.bind (run row6980Orientation.signs 6 0x725171522170715272512170)) = box6980_14_gram63_run16 := by decide +kernel

private theorem box6980_14_gram63_run : box6980_14_gram61_right.bind (run row6980Orientation.signs 22 0x72517152217071527251217071527251217071527251217072512170b5868673716370638753765371536153) = box6980_14_gram63_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x72517152217071527251217071527251217071527251217072512170b5868673716370638753765371536153 box6980_14_gram63_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x72517152217071527251217071527251217071527251217072512170 box6980_14_gram63_run8_eq (box6980_14_gram63_run16_eq))

private def box6980_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram63_run16 0 0 1 5 (379673666662) false).map Grid.toRows)
private def box6980_14_gram63_left : Option (Grid 12) := box6980_14_gram63_leftRows.map Grid.ofRows
private theorem box6980_14_gram63_left_eq : splitChild? row6980Orientation.signs box6980_14_gram63_run16 0 0 1 5 (379673666662) false = box6980_14_gram63_left := by decide +kernel

private def box6980_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram63_run16 0 0 1 5 (379673666662) true).map Grid.toRows)
private def box6980_14_gram63_right : Option (Grid 12) := box6980_14_gram63_rightRows.map Grid.ofRows
private theorem box6980_14_gram63_right_eq : splitChild? row6980Orientation.signs box6980_14_gram63_run16 0 0 1 5 (379673666662) true = box6980_14_gram63_right := by decide +kernel

private def box6980_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram63_left.bind (run row6980Orientation.signs 8 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143715272512170b3767653815372516521))).map Grid.toRows)
private def box6980_14_gram64_run0 : Option (Grid 12) := box6980_14_gram64_run0Rows.map Grid.ofRows
private theorem box6980_14_gram64_run0_eq : (box6980_14_gram63_left.bind (run row6980Orientation.signs 8 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143715272512170b3767653815372516521)) = box6980_14_gram64_run0 := by decide +kernel

private def box6980_14_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram64_run0.bind (run row6980Orientation.signs 8 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143))).map Grid.toRows)
private def box6980_14_gram64_run8 : Option (Grid 12) := box6980_14_gram64_run8Rows.map Grid.ofRows
private theorem box6980_14_gram64_run8_eq : (box6980_14_gram64_run0.bind (run row6980Orientation.signs 8 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143)) = box6980_14_gram64_run8 := by decide +kernel

private def box6980_14_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram64_run8.bind (run row6980Orientation.signs 8 0xb286b365b5627152326172516521827021707152725132512170715272512170))).map Grid.toRows)
private def box6980_14_gram64_run16 : Option (Grid 12) := box6980_14_gram64_run16Rows.map Grid.ofRows
private theorem box6980_14_gram64_run16_eq : (box6980_14_gram64_run8.bind (run row6980Orientation.signs 8 0xb286b365b5627152326172516521827021707152725132512170715272512170)) = box6980_14_gram64_run16 := by decide +kernel

private def box6980_14_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram64_run16.bind (run row6980Orientation.signs 8 0xb286b365b56271523261725165218270))).map Grid.toRows)
private def box6980_14_gram64_run24 : Option (Grid 12) := box6980_14_gram64_run24Rows.map Grid.ofRows
private theorem box6980_14_gram64_run24_eq : (box6980_14_gram64_run16.bind (run row6980Orientation.signs 8 0xb286b365b56271523261725165218270)) = box6980_14_gram64_run24 := by decide +kernel

private theorem box6980_14_gram64_run : box6980_14_gram63_left.bind (run row6980Orientation.signs 32 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143715272512170b3767653815372516521) = box6980_14_gram64_run24 :=
  run_from_eq row6980Orientation.signs 8 24 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143715272512170b3767653815372516521 box6980_14_gram64_run0_eq (run_from_eq row6980Orientation.signs 8 16 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143 box6980_14_gram64_run8_eq (run_from_eq row6980Orientation.signs 8 8 0xb286b365b5627152326172516521827021707152725132512170715272512170 box6980_14_gram64_run16_eq (box6980_14_gram64_run24_eq)))

private def box6980_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram64_run24 0 0 3 4 (39433010082225) false).map Grid.toRows)
private def box6980_14_gram64_left : Option (Grid 12) := box6980_14_gram64_leftRows.map Grid.ofRows
private theorem box6980_14_gram64_left_eq : splitChild? row6980Orientation.signs box6980_14_gram64_run24 0 0 3 4 (39433010082225) false = box6980_14_gram64_left := by decide +kernel

private def box6980_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram64_run24 0 0 3 4 (39433010082225) true).map Grid.toRows)
private def box6980_14_gram64_right : Option (Grid 12) := box6980_14_gram64_rightRows.map Grid.ofRows
private theorem box6980_14_gram64_right_eq : splitChild? row6980Orientation.signs box6980_14_gram64_run24 0 0 3 4 (39433010082225) true = box6980_14_gram64_right := by decide +kernel

private def box6980_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram64_left.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b4327251425132518431743154314031652121704230))).map Grid.toRows)
private def box6980_14_gram65_run0 : Option (Grid 12) := box6980_14_gram65_run0Rows.map Grid.ofRows
private theorem box6980_14_gram65_run0_eq : (box6980_14_gram64_left.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b4327251425132518431743154314031652121704230)) = box6980_14_gram65_run0 := by decide +kernel

private def box6980_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run0.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b43272514251))).map Grid.toRows)
private def box6980_14_gram65_run8 : Option (Grid 12) := box6980_14_gram65_run8Rows.map Grid.ofRows
private theorem box6980_14_gram65_run8_eq : (box6980_14_gram65_run0.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b43272514251)) = box6980_14_gram65_run8 := by decide +kernel

private def box6980_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run8.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a174))).map Grid.toRows)
private def box6980_14_gram65_run16 : Option (Grid 12) := box6980_14_gram65_run16Rows.map Grid.ofRows
private theorem box6980_14_gram65_run16_eq : (box6980_14_gram65_run8.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a174)) = box6980_14_gram65_run16 := by decide +kernel

private def box6980_14_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run16.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a5713261725132517431))).map Grid.toRows)
private def box6980_14_gram65_run24 : Option (Grid 12) := box6980_14_gram65_run24Rows.map Grid.ofRows
private theorem box6980_14_gram65_run24_eq : (box6980_14_gram65_run16.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a5713261725132517431)) = box6980_14_gram65_run24 := by decide +kernel

private def box6980_14_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run24.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b562))).map Grid.toRows)
private def box6980_14_gram65_run32 : Option (Grid 12) := box6980_14_gram65_run32Rows.map Grid.ofRows
private theorem box6980_14_gram65_run32_eq : (box6980_14_gram65_run24.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b562)) = box6980_14_gram65_run32 := by decide +kernel

private def box6980_14_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run32.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a6517251325174316521))).map Grid.toRows)
private def box6980_14_gram65_run40 : Option (Grid 12) := box6980_14_gram65_run40Rows.map Grid.ofRows
private theorem box6980_14_gram65_run40_eq : (box6980_14_gram65_run32.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a6517251325174316521)) = box6980_14_gram65_run40 := by decide +kernel

private def box6980_14_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run40.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432))).map Grid.toRows)
private def box6980_14_gram65_run48 : Option (Grid 12) := box6980_14_gram65_run48Rows.map Grid.ofRows
private theorem box6980_14_gram65_run48_eq : (box6980_14_gram65_run40.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432)) = box6980_14_gram65_run48 := by decide +kernel

private def box6980_14_gram65_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run48.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a2517251325121704230))).map Grid.toRows)
private def box6980_14_gram65_run56 : Option (Grid 12) := box6980_14_gram65_run56Rows.map Grid.ofRows
private theorem box6980_14_gram65_run56_eq : (box6980_14_gram65_run48.bind (run row6980Orientation.signs 8 0x21b6b1a4a17474637653b24374a2a172b4627152a2517251325121704230)) = box6980_14_gram65_run56 := by decide +kernel

private def box6980_14_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram65_run56.bind (run row6980Orientation.signs 7 0x21b6b1a4a17474637653b24374a2))).map Grid.toRows)
private def box6980_14_gram65_run64 : Option (Grid 12) := box6980_14_gram65_run64Rows.map Grid.ofRows
private theorem box6980_14_gram65_run64_eq : (box6980_14_gram65_run56.bind (run row6980Orientation.signs 7 0x21b6b1a4a17474637653b24374a2)) = box6980_14_gram65_run64 := by decide +kernel

private theorem box6980_14_gram65_run : box6980_14_gram64_left.bind (run row6980Orientation.signs 71 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b4327251425132518431743154314031652121704230) = box6980_14_gram65_run64 :=
  run_from_eq row6980Orientation.signs 8 63 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b4327251425132518431743154314031652121704230 box6980_14_gram65_run0_eq (run_from_eq row6980Orientation.signs 8 55 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b43272514251 box6980_14_gram65_run8_eq (run_from_eq row6980Orientation.signs 8 47 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a174 box6980_14_gram65_run16_eq (run_from_eq row6980Orientation.signs 8 39 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a5713261725132517431 box6980_14_gram65_run24_eq (run_from_eq row6980Orientation.signs 8 31 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b562 box6980_14_gram65_run32_eq (run_from_eq row6980Orientation.signs 8 23 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a6517251325174316521 box6980_14_gram65_run40_eq (run_from_eq row6980Orientation.signs 8 15 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432 box6980_14_gram65_run48_eq (run_from_eq row6980Orientation.signs 8 7 0x21b6b1a4a17474637653b24374a2a172b4627152a2517251325121704230 box6980_14_gram65_run56_eq (box6980_14_gram65_run64_eq))))))))

def box6980_14_gram65 : Tree 12 := .close 71 0x21b6b1a4a17474637653b24374a2a172b4627152a251725132512170423064ba42a7a2b6b365a174b2437152b432b5a1a5713261a651725132517431652121704230b365b165b194a174b243b5627152b432b5a1a57132617251325174316521217064304230b365b165b194a1747483b2439143b5627152b4327251425132518431743154314031652121704230
private theorem box6980_14_gram65_checked : box6980_14_gram65.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram65_run (by decide +kernel)

private def box6980_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram64_right.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b451645195415431b165b19454839143b4324251843142314230))).map Grid.toRows)
private def box6980_14_gram66_run0 : Option (Grid 12) := box6980_14_gram66_run0Rows.map Grid.ofRows
private theorem box6980_14_gram66_run0_eq : (box6980_14_gram64_right.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b451645195415431b165b19454839143b4324251843142314230)) = box6980_14_gram66_run0 := by decide +kernel

private def box6980_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram66_run0.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b451645195415431b165))).map Grid.toRows)
private def box6980_14_gram66_run8 : Option (Grid 12) := box6980_14_gram66_run8Rows.map Grid.ofRows
private theorem box6980_14_gram66_run8_eq : (box6980_14_gram66_run0.bind (run row6980Orientation.signs 8 0x64b996b89685b8948453b451645195415431b165)) = box6980_14_gram66_run8 := by decide +kernel

private def box6980_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram66_run8.bind (run row6980Orientation.signs 2 0x64b996b8))).map Grid.toRows)
private def box6980_14_gram66_run16 : Option (Grid 12) := box6980_14_gram66_run16Rows.map Grid.ofRows
private theorem box6980_14_gram66_run16_eq : (box6980_14_gram66_run8.bind (run row6980Orientation.signs 2 0x64b996b8)) = box6980_14_gram66_run16 := by decide +kernel

private theorem box6980_14_gram66_run : box6980_14_gram64_right.bind (run row6980Orientation.signs 18 0x64b996b89685b8948453b451645195415431b165b19454839143b4324251843142314230) = box6980_14_gram66_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x64b996b89685b8948453b451645195415431b165b19454839143b4324251843142314230 box6980_14_gram66_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x64b996b89685b8948453b451645195415431b165 box6980_14_gram66_run8_eq (box6980_14_gram66_run16_eq))

def box6980_14_gram66 : Tree 12 := .close 18 0x64b996b89685b8948453b451645195415431b165b19454839143b4324251843142314230
private theorem box6980_14_gram66_checked : box6980_14_gram66.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram66_run (by decide +kernel)

def box6980_14_gram64 : Tree 12 := .split 32 0xb286b365b562715232617251652182702170715272513251217071527251217071527251217071529381725121709143715272512170b3767653815372516521 3 4 (39433010082225) box6980_14_gram65 box6980_14_gram66
private theorem box6980_14_gram64_checked : box6980_14_gram64.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram64_run box6980_14_gram64_left_eq box6980_14_gram64_right_eq box6980_14_gram65_checked box6980_14_gram66_checked

private def box6980_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram63_right.bind (run row6980Orientation.signs 8 0x603232612130612032102175716361536152326172512170))).map Grid.toRows)
private def box6980_14_gram67_run0 : Option (Grid 12) := box6980_14_gram67_run0Rows.map Grid.ofRows
private theorem box6980_14_gram67_run0_eq : (box6980_14_gram63_right.bind (run row6980Orientation.signs 8 0x603232612130612032102175716361536152326172512170)) = box6980_14_gram67_run0 := by decide +kernel

private def box6980_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram67_run0.bind (run row6980Orientation.signs 4 0x6032326121306120))).map Grid.toRows)
private def box6980_14_gram67_run8 : Option (Grid 12) := box6980_14_gram67_run8Rows.map Grid.ofRows
private theorem box6980_14_gram67_run8_eq : (box6980_14_gram67_run0.bind (run row6980Orientation.signs 4 0x6032326121306120)) = box6980_14_gram67_run8 := by decide +kernel

private theorem box6980_14_gram67_run : box6980_14_gram63_right.bind (run row6980Orientation.signs 12 0x603232612130612032102175716361536152326172512170) = box6980_14_gram67_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x603232612130612032102175716361536152326172512170 box6980_14_gram67_run0_eq (box6980_14_gram67_run8_eq)

def box6980_14_gram67 : Tree 12 := .close 12 0x603232612130612032102175716361536152326172512170
private theorem box6980_14_gram67_checked : box6980_14_gram67.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram63_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram67_run (by decide +kernel)

def box6980_14_gram63 : Tree 12 := .split 22 0x72517152217071527251217071527251217071527251217072512170b5868673716370638753765371536153 1 5 (379673666662) box6980_14_gram64 box6980_14_gram67
private theorem box6980_14_gram63_checked : box6980_14_gram63.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram63_run box6980_14_gram63_left_eq box6980_14_gram63_right_eq box6980_14_gram64_checked box6980_14_gram67_checked

def box6980_14_gram61 : Tree 12 := .split 2 0x54314031 3 5 (-89440507222958) box6980_14_gram62 box6980_14_gram63
private theorem box6980_14_gram61_checked : box6980_14_gram61.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box6980_14_gram61_run box6980_14_gram61_left_eq box6980_14_gram61_right_eq box6980_14_gram62_checked box6980_14_gram63_checked

private def box6980_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram60_right.bind (run row6980Orientation.signs 4 0xb470743054104031))).map Grid.toRows)
private def box6980_14_gram68_run0 : Option (Grid 12) := box6980_14_gram68_run0Rows.map Grid.ofRows
private theorem box6980_14_gram68_run0_eq : (box6980_14_gram60_right.bind (run row6980Orientation.signs 4 0xb470743054104031)) = box6980_14_gram68_run0 := by decide +kernel

private theorem box6980_14_gram68_run : box6980_14_gram60_right.bind (run row6980Orientation.signs 4 0xb470743054104031) = box6980_14_gram68_run0 :=
  box6980_14_gram68_run0_eq

private def box6980_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram68_run0 0 0 3 5 (-89440507222958) false).map Grid.toRows)
private def box6980_14_gram68_left : Option (Grid 12) := box6980_14_gram68_leftRows.map Grid.ofRows
private theorem box6980_14_gram68_left_eq : splitChild? row6980Orientation.signs box6980_14_gram68_run0 0 0 3 5 (-89440507222958) false = box6980_14_gram68_left := by decide +kernel

private def box6980_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_14_gram68_run0 0 0 3 5 (-89440507222958) true).map Grid.toRows)
private def box6980_14_gram68_right : Option (Grid 12) := box6980_14_gram68_rightRows.map Grid.ofRows
private theorem box6980_14_gram68_right_eq : splitChild? row6980Orientation.signs box6980_14_gram68_run0 0 0 3 5 (-89440507222958) true = box6980_14_gram68_right := by decide +kernel

private def box6980_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram68_left.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a17471635163765371536153b562645165315431))).map Grid.toRows)
private def box6980_14_gram69_run0 : Option (Grid 12) := box6980_14_gram69_run0Rows.map Grid.ofRows
private theorem box6980_14_gram69_run0_eq : (box6980_14_gram68_left.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a17471635163765371536153b562645165315431)) = box6980_14_gram69_run0 := by decide +kernel

private def box6980_14_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram69_run0.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a1747163))).map Grid.toRows)
private def box6980_14_gram69_run8 : Option (Grid 12) := box6980_14_gram69_run8Rows.map Grid.ofRows
private theorem box6980_14_gram69_run8_eq : (box6980_14_gram69_run0.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a1747163)) = box6980_14_gram69_run8 := by decide +kernel

private def box6980_14_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram69_run8.bind (run row6980Orientation.signs 7 0x51b4b5645483b562b5a1a5716451))).map Grid.toRows)
private def box6980_14_gram69_run16 : Option (Grid 12) := box6980_14_gram69_run16Rows.map Grid.ofRows
private theorem box6980_14_gram69_run16_eq : (box6980_14_gram69_run8.bind (run row6980Orientation.signs 7 0x51b4b5645483b562b5a1a5716451)) = box6980_14_gram69_run16 := by decide +kernel

private theorem box6980_14_gram69_run : box6980_14_gram68_left.bind (run row6980Orientation.signs 23 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a17471635163765371536153b562645165315431) = box6980_14_gram69_run16 :=
  run_from_eq row6980Orientation.signs 8 15 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a17471635163765371536153b562645165315431 box6980_14_gram69_run0_eq (run_from_eq row6980Orientation.signs 8 7 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a1747163 box6980_14_gram69_run8_eq (box6980_14_gram69_run16_eq))

def box6980_14_gram69 : Tree 12 := .close 23 0x51b4b5645483b562b5a1a57164516531543184b9b865b465b165a17471635163765371536153b562645165315431
private theorem box6980_14_gram69_checked : box6980_14_gram69.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box6980_14_gram69_run (by decide +kernel)

private def box6980_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram68_right.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a651645165212170a5717251b470a1747163706376537453715361535431))).map Grid.toRows)
private def box6980_14_gram70_run0 : Option (Grid 12) := box6980_14_gram70_run0Rows.map Grid.ofRows
private theorem box6980_14_gram70_run0_eq : (box6980_14_gram68_right.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a651645165212170a5717251b470a1747163706376537453715361535431)) = box6980_14_gram70_run0 := by decide +kernel

private def box6980_14_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram70_run0.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a651645165212170a5717251b470))).map Grid.toRows)
private def box6980_14_gram70_run8 : Option (Grid 12) := box6980_14_gram70_run8Rows.map Grid.ofRows
private theorem box6980_14_gram70_run8_eq : (box6980_14_gram70_run0.bind (run row6980Orientation.signs 8 0x54717461546164bab4767653a651645165212170a5717251b470)) = box6980_14_gram70_run8 := by decide +kernel

private def box6980_14_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_14_gram70_run8.bind (run row6980Orientation.signs 5 0x54717461546164bab476))).map Grid.toRows)
private def box6980_14_gram70_run16 : Option (Grid 12) := box6980_14_gram70_run16Rows.map Grid.ofRows
private theorem box6980_14_gram70_run16_eq : (box6980_14_gram70_run8.bind (run row6980Orientation.signs 5 0x54717461546164bab476)) = box6980_14_gram70_run16 := by decide +kernel

private theorem box6980_14_gram70_run : box6980_14_gram68_right.bind (run row6980Orientation.signs 21 0x54717461546164bab4767653a651645165212170a5717251b470a1747163706376537453715361535431) = box6980_14_gram70_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x54717461546164bab4767653a651645165212170a5717251b470a1747163706376537453715361535431 box6980_14_gram70_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x54717461546164bab4767653a651645165212170a5717251b470 box6980_14_gram70_run8_eq (box6980_14_gram70_run16_eq))

def box6980_14_gram70 : Tree 12 := .close 21 0x54717461546164bab4767653a651645165212170a5717251b470a1747163706376537453715361535431
private theorem box6980_14_gram70_checked : box6980_14_gram70.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram68_right = true :=
  Tree.checkToFrom_close_eq box6980_14_gram70_run (by decide +kernel)

def box6980_14_gram68 : Tree 12 := .split 4 0xb470743054104031 3 5 (-89440507222958) box6980_14_gram69 box6980_14_gram70
private theorem box6980_14_gram68_checked : box6980_14_gram68.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram68_run box6980_14_gram68_left_eq box6980_14_gram68_right_eq box6980_14_gram69_checked box6980_14_gram70_checked

def box6980_14_gram60 : Tree 12 := .split 11 0xb0626521b286b15282702170b5867063615376515031 3 4 (50087657905741) box6980_14_gram61 box6980_14_gram68
theorem box6980_14_gram60_checked : box6980_14_gram60.checkToFrom row6980Orientation.signs (fun _ => false) box6980_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box6980_14_gram60_run box6980_14_gram60_left_eq box6980_14_gram60_right_eq box6980_14_gram61_checked box6980_14_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
