module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box15.Bounds

/-! # Gram checks for row 6980 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram36_right.bind (run row6980Orientation.signs 8 0x71637063938696855072b06254717651725165212170b386b28671637063b562b15276517251652182702170b586867371637063615376517251))).map Grid.toRows)
private def box6980_15_gram60_run0 : Option (Grid 12) := box6980_15_gram60_run0Rows.map Grid.ofRows
private theorem box6980_15_gram60_run0_eq : (box6980_15_gram36_right.bind (run row6980Orientation.signs 8 0x71637063938696855072b06254717651725165212170b386b28671637063b562b15276517251652182702170b586867371637063615376517251)) = box6980_15_gram60_run0 := by decide +kernel

private def box6980_15_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram60_run0.bind (run row6980Orientation.signs 8 0x71637063938696855072b06254717651725165212170b386b28671637063b562b1527651725165218270))).map Grid.toRows)
private def box6980_15_gram60_run8 : Option (Grid 12) := box6980_15_gram60_run8Rows.map Grid.ofRows
private theorem box6980_15_gram60_run8_eq : (box6980_15_gram60_run0.bind (run row6980Orientation.signs 8 0x71637063938696855072b06254717651725165212170b386b28671637063b562b1527651725165218270)) = box6980_15_gram60_run8 := by decide +kernel

private def box6980_15_gram60_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram60_run8.bind (run row6980Orientation.signs 8 0x71637063938696855072b06254717651725165212170b386b286))).map Grid.toRows)
private def box6980_15_gram60_run16 : Option (Grid 12) := box6980_15_gram60_run16Rows.map Grid.ofRows
private theorem box6980_15_gram60_run16_eq : (box6980_15_gram60_run8.bind (run row6980Orientation.signs 8 0x71637063938696855072b06254717651725165212170b386b286)) = box6980_15_gram60_run16 := by decide +kernel

private def box6980_15_gram60_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram60_run16.bind (run row6980Orientation.signs 5 0x71637063938696855072))).map Grid.toRows)
private def box6980_15_gram60_run24 : Option (Grid 12) := box6980_15_gram60_run24Rows.map Grid.ofRows
private theorem box6980_15_gram60_run24_eq : (box6980_15_gram60_run16.bind (run row6980Orientation.signs 5 0x71637063938696855072)) = box6980_15_gram60_run24 := by decide +kernel

private theorem box6980_15_gram60_run : box6980_15_gram36_right.bind (run row6980Orientation.signs 29 0x71637063938696855072b06254717651725165212170b386b28671637063b562b15276517251652182702170b586867371637063615376517251) = box6980_15_gram60_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x71637063938696855072b06254717651725165212170b386b28671637063b562b15276517251652182702170b586867371637063615376517251 box6980_15_gram60_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x71637063938696855072b06254717651725165212170b386b28671637063b562b1527651725165218270 box6980_15_gram60_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x71637063938696855072b06254717651725165212170b386b286 box6980_15_gram60_run16_eq (box6980_15_gram60_run24_eq)))

private def box6980_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram60_run24 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box6980_15_gram60_left : Option (Grid 12) := box6980_15_gram60_leftRows.map Grid.ofRows
private theorem box6980_15_gram60_left_eq : splitChild? row6980Orientation.signs box6980_15_gram60_run24 0 0 3 4 (50928217492741) false = box6980_15_gram60_left := by decide +kernel

private def box6980_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram60_run24 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box6980_15_gram60_right : Option (Grid 12) := box6980_15_gram60_rightRows.map Grid.ofRows
private theorem box6980_15_gram60_right_eq : splitChild? row6980Orientation.signs box6980_15_gram60_run24 0 0 3 4 (50928217492741) true = box6980_15_gram60_right := by decide +kernel

private def box6980_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram60_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_15_gram61_run0 : Option (Grid 12) := box6980_15_gram61_run0Rows.map Grid.ofRows
private theorem box6980_15_gram61_run0_eq : (box6980_15_gram60_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_15_gram61_run0 := by decide +kernel

private theorem box6980_15_gram61_run : box6980_15_gram60_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_15_gram61_run0 :=
  box6980_15_gram61_run0_eq

private def box6980_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram61_run0 0 0 3 5 (-89042814089373) false).map Grid.toRows)
private def box6980_15_gram61_left : Option (Grid 12) := box6980_15_gram61_leftRows.map Grid.ofRows
private theorem box6980_15_gram61_left_eq : splitChild? row6980Orientation.signs box6980_15_gram61_run0 0 0 3 5 (-89042814089373) false = box6980_15_gram61_left := by decide +kernel

private def box6980_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram61_run0 0 0 3 5 (-89042814089373) true).map Grid.toRows)
private def box6980_15_gram61_right : Option (Grid 12) := box6980_15_gram61_rightRows.map Grid.ofRows
private theorem box6980_15_gram61_right_eq : splitChild? row6980Orientation.signs box6980_15_gram61_run0 0 0 3 5 (-89042814089373) true = box6980_15_gram61_right := by decide +kernel

private def box6980_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram61_left.bind (run row6980Orientation.signs 8 0x60525061605161535062536150616531603151636153))).map Grid.toRows)
private def box6980_15_gram62_run0 : Option (Grid 12) := box6980_15_gram62_run0Rows.map Grid.ofRows
private theorem box6980_15_gram62_run0_eq : (box6980_15_gram61_left.bind (run row6980Orientation.signs 8 0x60525061605161535062536150616531603151636153)) = box6980_15_gram62_run0 := by decide +kernel

private def box6980_15_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram62_run0.bind (run row6980Orientation.signs 3 0x605250616051))).map Grid.toRows)
private def box6980_15_gram62_run8 : Option (Grid 12) := box6980_15_gram62_run8Rows.map Grid.ofRows
private theorem box6980_15_gram62_run8_eq : (box6980_15_gram62_run0.bind (run row6980Orientation.signs 3 0x605250616051)) = box6980_15_gram62_run8 := by decide +kernel

private theorem box6980_15_gram62_run : box6980_15_gram61_left.bind (run row6980Orientation.signs 11 0x60525061605161535062536150616531603151636153) = box6980_15_gram62_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x60525061605161535062536150616531603151636153 box6980_15_gram62_run0_eq (box6980_15_gram62_run8_eq)

def box6980_15_gram62 : Tree 12 := .close 11 0x60525061605161535062536150616531603151636153
private theorem box6980_15_gram62_checked : box6980_15_gram62.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram62_run (by decide +kernel)

private def box6980_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram61_right.bind (run row6980Orientation.signs 8 0x715272512170725121708673716370638753765371536153))).map Grid.toRows)
private def box6980_15_gram63_run0 : Option (Grid 12) := box6980_15_gram63_run0Rows.map Grid.ofRows
private theorem box6980_15_gram63_run0_eq : (box6980_15_gram61_right.bind (run row6980Orientation.signs 8 0x715272512170725121708673716370638753765371536153)) = box6980_15_gram63_run0 := by decide +kernel

private def box6980_15_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram63_run0.bind (run row6980Orientation.signs 4 0x7152725121707251))).map Grid.toRows)
private def box6980_15_gram63_run8 : Option (Grid 12) := box6980_15_gram63_run8Rows.map Grid.ofRows
private theorem box6980_15_gram63_run8_eq : (box6980_15_gram63_run0.bind (run row6980Orientation.signs 4 0x7152725121707251)) = box6980_15_gram63_run8 := by decide +kernel

private theorem box6980_15_gram63_run : box6980_15_gram61_right.bind (run row6980Orientation.signs 12 0x715272512170725121708673716370638753765371536153) = box6980_15_gram63_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x715272512170725121708673716370638753765371536153 box6980_15_gram63_run0_eq (box6980_15_gram63_run8_eq)

private def box6980_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram63_run8 0 0 1 5 (-736822812425) false).map Grid.toRows)
private def box6980_15_gram63_left : Option (Grid 12) := box6980_15_gram63_leftRows.map Grid.ofRows
private theorem box6980_15_gram63_left_eq : splitChild? row6980Orientation.signs box6980_15_gram63_run8 0 0 1 5 (-736822812425) false = box6980_15_gram63_left := by decide +kernel

private def box6980_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram63_run8 0 0 1 5 (-736822812425) true).map Grid.toRows)
private def box6980_15_gram63_right : Option (Grid 12) := box6980_15_gram63_rightRows.map Grid.ofRows
private theorem box6980_15_gram63_right_eq : splitChild? row6980Orientation.signs box6980_15_gram63_run8 0 0 1 5 (-736822812425) true = box6980_15_gram63_right := by decide +kernel

private def box6980_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram63_left.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143715293817251217074839143715284312170b376765381537153725150316521))).map Grid.toRows)
private def box6980_15_gram64_run0 : Option (Grid 12) := box6980_15_gram64_run0Rows.map Grid.ofRows
private theorem box6980_15_gram64_run0_eq : (box6980_15_gram63_left.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143715293817251217074839143715284312170b376765381537153725150316521)) = box6980_15_gram64_run0 := by decide +kernel

private def box6980_15_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_run0.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b56271527251743165218270217071523261725121707152725121709143715293817251217091437152938172512170914371529381725121707483914371528431))).map Grid.toRows)
private def box6980_15_gram64_run8 : Option (Grid 12) := box6980_15_gram64_run8Rows.map Grid.ofRows
private theorem box6980_15_gram64_run8_eq : (box6980_15_gram64_run0.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b56271527251743165218270217071523261725121707152725121709143715293817251217091437152938172512170914371529381725121707483914371528431)) = box6980_15_gram64_run8 := by decide +kernel

private def box6980_15_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_run8.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143))).map Grid.toRows)
private def box6980_15_gram64_run16 : Option (Grid 12) := box6980_15_gram64_run16Rows.map Grid.ofRows
private theorem box6980_15_gram64_run16_eq : (box6980_15_gram64_run8.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143)) = box6980_15_gram64_run16 := by decide +kernel

private def box6980_15_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_run16.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b5627152725174316521827021707152326172512170715272512170914371529381))).map Grid.toRows)
private def box6980_15_gram64_run24 : Option (Grid 12) := box6980_15_gram64_run24Rows.map Grid.ofRows
private theorem box6980_15_gram64_run24_eq : (box6980_15_gram64_run16.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b5627152725174316521827021707152326172512170715272512170914371529381)) = box6980_15_gram64_run24 := by decide +kernel

private def box6980_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_run24.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b56271527251743165218270217071523261))).map Grid.toRows)
private def box6980_15_gram64_run32 : Option (Grid 12) := box6980_15_gram64_run32Rows.map Grid.ofRows
private theorem box6980_15_gram64_run32_eq : (box6980_15_gram64_run24.bind (run row6980Orientation.signs 8 0xb286b165b1a4a174b56271527251743165218270217071523261)) = box6980_15_gram64_run32 := by decide +kernel

private def box6980_15_gram64_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_run32.bind (run row6980Orientation.signs 5 0xb286b165b1a4a174b562))).map Grid.toRows)
private def box6980_15_gram64_run40 : Option (Grid 12) := box6980_15_gram64_run40Rows.map Grid.ofRows
private theorem box6980_15_gram64_run40_eq : (box6980_15_gram64_run32.bind (run row6980Orientation.signs 5 0xb286b165b1a4a174b562)) = box6980_15_gram64_run40 := by decide +kernel

private theorem box6980_15_gram64_run : box6980_15_gram63_left.bind (run row6980Orientation.signs 45 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143715293817251217074839143715284312170b376765381537153725150316521) = box6980_15_gram64_run40 :=
  run_from_eq row6980Orientation.signs 8 37 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143715293817251217074839143715284312170b376765381537153725150316521 box6980_15_gram64_run0_eq (run_from_eq row6980Orientation.signs 8 29 0xb286b165b1a4a174b56271527251743165218270217071523261725121707152725121709143715293817251217091437152938172512170914371529381725121707483914371528431 box6980_15_gram64_run8_eq (run_from_eq row6980Orientation.signs 8 21 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143 box6980_15_gram64_run16_eq (run_from_eq row6980Orientation.signs 8 13 0xb286b165b1a4a174b5627152725174316521827021707152326172512170715272512170914371529381 box6980_15_gram64_run24_eq (run_from_eq row6980Orientation.signs 8 5 0xb286b165b1a4a174b56271527251743165218270217071523261 box6980_15_gram64_run32_eq (box6980_15_gram64_run40_eq)))))

private def box6980_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram64_run40 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram64_left : Option (Grid 12) := box6980_15_gram64_leftRows.map Grid.ofRows
private theorem box6980_15_gram64_left_eq : splitChild? row6980Orientation.signs box6980_15_gram64_run40 0 0 3 4 (40402294723171) false = box6980_15_gram64_left := by decide +kernel

private def box6980_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram64_run40 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram64_right : Option (Grid 12) := box6980_15_gram64_rightRows.map Grid.ofRows
private theorem box6980_15_gram64_right_eq : splitChild? row6980Orientation.signs box6980_15_gram64_run40 0 0 3 4 (40402294723171) true = box6980_15_gram64_right := by decide +kernel

private def box6980_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365a1747483914342513251743154314031))).map Grid.toRows)
private def box6980_15_gram65_run0 : Option (Grid 12) := box6980_15_gram65_run0Rows.map Grid.ofRows
private theorem box6980_15_gram65_run0_eq : (box6980_15_gram64_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365a1747483914342513251743154314031)) = box6980_15_gram65_run0 := by decide +kernel

private def box6980_15_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365))).map Grid.toRows)
private def box6980_15_gram65_run8 : Option (Grid 12) := box6980_15_gram65_run8Rows.map Grid.ofRows
private theorem box6980_15_gram65_run8_eq : (box6980_15_gram65_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365)) = box6980_15_gram65_run8 := by decide +kernel

private def box6980_15_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651))).map Grid.toRows)
private def box6980_15_gram65_run16 : Option (Grid 12) := box6980_15_gram65_run16Rows.map Grid.ofRows
private theorem box6980_15_gram65_run16_eq : (box6980_15_gram65_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651)) = box6980_15_gram65_run16 := by decide +kernel

private def box6980_15_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432))).map Grid.toRows)
private def box6980_15_gram65_run24 : Option (Grid 12) := box6980_15_gram65_run24Rows.map Grid.ofRows
private theorem box6980_15_gram65_run24_eq : (box6980_15_gram65_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432)) = box6980_15_gram65_run24 := by decide +kernel

private def box6980_15_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a651))).map Grid.toRows)
private def box6980_15_gram65_run32 : Option (Grid 12) := box6980_15_gram65_run32Rows.map Grid.ofRows
private theorem box6980_15_gram65_run32_eq : (box6980_15_gram65_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a651)) = box6980_15_gram65_run32 := by decide +kernel

private def box6980_15_gram65_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run32.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7))).map Grid.toRows)
private def box6980_15_gram65_run40 : Option (Grid 12) := box6980_15_gram65_run40Rows.map Grid.ofRows
private theorem box6980_15_gram65_run40_eq : (box6980_15_gram65_run32.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7)) = box6980_15_gram65_run40 := by decide +kernel

private def box6980_15_gram65_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run40.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a251))).map Grid.toRows)
private def box6980_15_gram65_run48 : Option (Grid 12) := box6980_15_gram65_run48Rows.map Grid.ofRows
private theorem box6980_15_gram65_run48_eq : (box6980_15_gram65_run40.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a274745374a2b46254614261a251)) = box6980_15_gram65_run48 := by decide +kernel

private def box6980_15_gram65_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram65_run48.bind (run row6980Orientation.signs 2 0x21b6b2a4))).map Grid.toRows)
private def box6980_15_gram65_run56 : Option (Grid 12) := box6980_15_gram65_run56Rows.map Grid.ofRows
private theorem box6980_15_gram65_run56_eq : (box6980_15_gram65_run48.bind (run row6980Orientation.signs 2 0x21b6b2a4)) = box6980_15_gram65_run56 := by decide +kernel

private theorem box6980_15_gram65_run : box6980_15_gram64_left.bind (run row6980Orientation.signs 58 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365a1747483914342513251743154314031) = box6980_15_gram65_run56 :=
  run_from_eq row6980Orientation.signs 8 50 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365a1747483914342513251743154314031 box6980_15_gram65_run0_eq (run_from_eq row6980Orientation.signs 8 42 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365 box6980_15_gram65_run8_eq (run_from_eq row6980Orientation.signs 8 34 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651 box6980_15_gram65_run16_eq (run_from_eq row6980Orientation.signs 8 26 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432 box6980_15_gram65_run24_eq (run_from_eq row6980Orientation.signs 8 18 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a651 box6980_15_gram65_run32_eq (run_from_eq row6980Orientation.signs 8 10 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7 box6980_15_gram65_run40_eq (run_from_eq row6980Orientation.signs 8 2 0x21b6b2a4b194a274745374a2b46254614261a251 box6980_15_gram65_run48_eq (box6980_15_gram65_run56_eq)))))))

def box6980_15_gram65 : Tree 12 := .close 58 0x21b6b2a4b194a274745374a2b46254614261a25164ba42a7a2b6b243b462b43264ba42a7a2b6b3657463b243b432b5a1a571a6514251643064bab365b194a1747463b432b5a1546164bab365b194b432b5a1a651b1947653b243b432a57142305410b365a1747483914342513251743154314031
private theorem box6980_15_gram65_checked : box6980_15_gram65.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram65_run (by decide +kernel)

private def box6980_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram64_right.bind (run row6980Orientation.signs 8 0x60526051654164b996b854b6b5869685b89484535072b4516451954154316521542121704230))).map Grid.toRows)
private def box6980_15_gram66_run0 : Option (Grid 12) := box6980_15_gram66_run0Rows.map Grid.ofRows
private theorem box6980_15_gram66_run0_eq : (box6980_15_gram64_right.bind (run row6980Orientation.signs 8 0x60526051654164b996b854b6b5869685b89484535072b4516451954154316521542121704230)) = box6980_15_gram66_run0 := by decide +kernel

private def box6980_15_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram66_run0.bind (run row6980Orientation.signs 8 0x60526051654164b996b854b6b5869685b89484535072))).map Grid.toRows)
private def box6980_15_gram66_run8 : Option (Grid 12) := box6980_15_gram66_run8Rows.map Grid.ofRows
private theorem box6980_15_gram66_run8_eq : (box6980_15_gram66_run0.bind (run row6980Orientation.signs 8 0x60526051654164b996b854b6b5869685b89484535072)) = box6980_15_gram66_run8 := by decide +kernel

private def box6980_15_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram66_run8.bind (run row6980Orientation.signs 3 0x605260516541))).map Grid.toRows)
private def box6980_15_gram66_run16 : Option (Grid 12) := box6980_15_gram66_run16Rows.map Grid.ofRows
private theorem box6980_15_gram66_run16_eq : (box6980_15_gram66_run8.bind (run row6980Orientation.signs 3 0x605260516541)) = box6980_15_gram66_run16 := by decide +kernel

private theorem box6980_15_gram66_run : box6980_15_gram64_right.bind (run row6980Orientation.signs 19 0x60526051654164b996b854b6b5869685b89484535072b4516451954154316521542121704230) = box6980_15_gram66_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x60526051654164b996b854b6b5869685b89484535072b4516451954154316521542121704230 box6980_15_gram66_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x60526051654164b996b854b6b5869685b89484535072 box6980_15_gram66_run8_eq (box6980_15_gram66_run16_eq))

def box6980_15_gram66 : Tree 12 := .close 19 0x60526051654164b996b854b6b5869685b89484535072b4516451954154316521542121704230
private theorem box6980_15_gram66_checked : box6980_15_gram66.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram66_run (by decide +kernel)

def box6980_15_gram64 : Tree 12 := .split 45 0xb286b165b1a4a174b562715272517431652182702170715232617251217071527251217091437152938172512170914371529381725121709143715293817251217074839143715284312170b376765381537153725150316521 3 4 (40402294723171) box6980_15_gram65 box6980_15_gram66
private theorem box6980_15_gram64_checked : box6980_15_gram64.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram63_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram64_run box6980_15_gram64_left_eq box6980_15_gram64_right_eq box6980_15_gram65_checked box6980_15_gram66_checked

private def box6980_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram63_right.bind (run row6980Orientation.signs 8 0x61526132326121303210217571636153326172512170))).map Grid.toRows)
private def box6980_15_gram67_run0 : Option (Grid 12) := box6980_15_gram67_run0Rows.map Grid.ofRows
private theorem box6980_15_gram67_run0_eq : (box6980_15_gram63_right.bind (run row6980Orientation.signs 8 0x61526132326121303210217571636153326172512170)) = box6980_15_gram67_run0 := by decide +kernel

private def box6980_15_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram67_run0.bind (run row6980Orientation.signs 3 0x615261323261))).map Grid.toRows)
private def box6980_15_gram67_run8 : Option (Grid 12) := box6980_15_gram67_run8Rows.map Grid.ofRows
private theorem box6980_15_gram67_run8_eq : (box6980_15_gram67_run0.bind (run row6980Orientation.signs 3 0x615261323261)) = box6980_15_gram67_run8 := by decide +kernel

private theorem box6980_15_gram67_run : box6980_15_gram63_right.bind (run row6980Orientation.signs 11 0x61526132326121303210217571636153326172512170) = box6980_15_gram67_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x61526132326121303210217571636153326172512170 box6980_15_gram67_run0_eq (box6980_15_gram67_run8_eq)

def box6980_15_gram67 : Tree 12 := .close 11 0x61526132326121303210217571636153326172512170
private theorem box6980_15_gram67_checked : box6980_15_gram67.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram67_run (by decide +kernel)

def box6980_15_gram63 : Tree 12 := .split 12 0x715272512170725121708673716370638753765371536153 1 5 (-736822812425) box6980_15_gram64 box6980_15_gram67
private theorem box6980_15_gram63_checked : box6980_15_gram63.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram61_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram63_run box6980_15_gram63_left_eq box6980_15_gram63_right_eq box6980_15_gram64_checked box6980_15_gram67_checked

def box6980_15_gram61 : Tree 12 := .split 1 0x4031 3 5 (-89042814089373) box6980_15_gram62 box6980_15_gram63
private theorem box6980_15_gram61_checked : box6980_15_gram61.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram61_run box6980_15_gram61_left_eq box6980_15_gram61_right_eq box6980_15_gram62_checked box6980_15_gram63_checked

private def box6980_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram60_right.bind (run row6980Orientation.signs 8 0xa651a570a071a041a174b470743054109143904390414031))).map Grid.toRows)
private def box6980_15_gram68_run0 : Option (Grid 12) := box6980_15_gram68_run0Rows.map Grid.ofRows
private theorem box6980_15_gram68_run0_eq : (box6980_15_gram60_right.bind (run row6980Orientation.signs 8 0xa651a570a071a041a174b470743054109143904390414031)) = box6980_15_gram68_run0 := by decide +kernel

private def box6980_15_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram68_run0.bind (run row6980Orientation.signs 4 0xa651a570a071a041))).map Grid.toRows)
private def box6980_15_gram68_run8 : Option (Grid 12) := box6980_15_gram68_run8Rows.map Grid.ofRows
private theorem box6980_15_gram68_run8_eq : (box6980_15_gram68_run0.bind (run row6980Orientation.signs 4 0xa651a570a071a041)) = box6980_15_gram68_run8 := by decide +kernel

private theorem box6980_15_gram68_run : box6980_15_gram60_right.bind (run row6980Orientation.signs 12 0xa651a570a071a041a174b470743054109143904390414031) = box6980_15_gram68_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0xa651a570a071a041a174b470743054109143904390414031 box6980_15_gram68_run0_eq (box6980_15_gram68_run8_eq)

private def box6980_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram68_run8 0 0 3 5 (-89042814089373) false).map Grid.toRows)
private def box6980_15_gram68_left : Option (Grid 12) := box6980_15_gram68_leftRows.map Grid.ofRows
private theorem box6980_15_gram68_left_eq : splitChild? row6980Orientation.signs box6980_15_gram68_run8 0 0 3 5 (-89042814089373) false = box6980_15_gram68_left := by decide +kernel

private def box6980_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram68_run8 0 0 3 5 (-89042814089373) true).map Grid.toRows)
private def box6980_15_gram68_right : Option (Grid 12) := box6980_15_gram68_rightRows.map Grid.ofRows
private theorem box6980_15_gram68_right_eq : splitChild? row6980Orientation.signs box6980_15_gram68_run8 0 0 3 5 (-89042814089373) true = box6980_15_gram68_right := by decide +kernel

private def box6980_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram68_left.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b873716351638753765371536153b562645165315431))).map Grid.toRows)
private def box6980_15_gram69_run0 : Option (Grid 12) := box6980_15_gram69_run0Rows.map Grid.ofRows
private theorem box6980_15_gram69_run0_eq : (box6980_15_gram68_left.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b873716351638753765371536153b562645165315431)) = box6980_15_gram69_run0 := by decide +kernel

private def box6980_15_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram69_run0.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b87371635163))).map Grid.toRows)
private def box6980_15_gram69_run8 : Option (Grid 12) := box6980_15_gram69_run8Rows.map Grid.ofRows
private theorem box6980_15_gram69_run8_eq : (box6980_15_gram69_run0.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b87371635163)) = box6980_15_gram69_run8 := by decide +kernel

private def box6980_15_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram69_run8.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a571536164516531))).map Grid.toRows)
private def box6980_15_gram69_run16 : Option (Grid 12) := box6980_15_gram69_run16Rows.map Grid.ofRows
private theorem box6980_15_gram69_run16_eq : (box6980_15_gram69_run8.bind (run row6980Orientation.signs 8 0x51b4b5645483b562b5a1a571536164516531)) = box6980_15_gram69_run16 := by decide +kernel

private def box6980_15_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram69_run16.bind (run row6980Orientation.signs 1 0x51b4))).map Grid.toRows)
private def box6980_15_gram69_run24 : Option (Grid 12) := box6980_15_gram69_run24Rows.map Grid.ofRows
private theorem box6980_15_gram69_run24_eq : (box6980_15_gram69_run16.bind (run row6980Orientation.signs 1 0x51b4)) = box6980_15_gram69_run24 := by decide +kernel

private theorem box6980_15_gram69_run : box6980_15_gram68_left.bind (run row6980Orientation.signs 25 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b873716351638753765371536153b562645165315431) = box6980_15_gram69_run24 :=
  run_from_eq row6980Orientation.signs 8 17 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b873716351638753765371536153b562645165315431 box6980_15_gram69_run0_eq (run_from_eq row6980Orientation.signs 8 9 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b87371635163 box6980_15_gram69_run8_eq (run_from_eq row6980Orientation.signs 8 1 0x51b4b5645483b562b5a1a571536164516531 box6980_15_gram69_run16_eq (box6980_15_gram69_run24_eq)))

def box6980_15_gram69 : Tree 12 := .close 25 0x51b4b5645483b562b5a1a571536164516531543184b9b465b165a174b873716351638753765371536153b562645165315431
private theorem box6980_15_gram69_checked : box6980_15_gram69.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram68_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram69_run (by decide +kernel)

private def box6980_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram68_right.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a174956486737163706387537653745381537153615364515431))).map Grid.toRows)
private def box6980_15_gram70_run0 : Option (Grid 12) := box6980_15_gram70_run0Rows.map Grid.ofRows
private theorem box6980_15_gram70_run0_eq : (box6980_15_gram68_right.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a174956486737163706387537653745381537153615364515431)) = box6980_15_gram70_run0 := by decide +kernel

private def box6980_15_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run0.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a1749564867371637063))).map Grid.toRows)
private def box6980_15_gram70_run8 : Option (Grid 12) := box6980_15_gram70_run8Rows.map Grid.ofRows
private theorem box6980_15_gram70_run8_eq : (box6980_15_gram70_run0.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a1749564867371637063)) = box6980_15_gram70_run8 := by decide +kernel

private def box6980_15_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run8.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b476))).map Grid.toRows)
private def box6980_15_gram70_run16 : Option (Grid 12) := box6980_15_gram70_run16Rows.map Grid.ofRows
private theorem box6980_15_gram70_run16_eq : (box6980_15_gram70_run8.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b476)) = box6980_15_gram70_run16 := by decide +kernel

private def box6980_15_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run16.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a651645172518431))).map Grid.toRows)
private def box6980_15_gram70_run24 : Option (Grid 12) := box6980_15_gram70_run24Rows.map Grid.ofRows
private theorem box6980_15_gram70_run24_eq : (box6980_15_gram70_run16.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a651645172518431)) = box6980_15_gram70_run24 := by decide +kernel

private def box6980_15_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run24.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b46582659564))).map Grid.toRows)
private def box6980_15_gram70_run32 : Option (Grid 12) := box6980_15_gram70_run32Rows.map Grid.ofRows
private theorem box6980_15_gram70_run32_eq : (box6980_15_gram70_run24.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b46582659564)) = box6980_15_gram70_run32 := by decide +kernel

private def box6980_15_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run32.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b462974274329271546142616451725132516521217054604230))).map Grid.toRows)
private def box6980_15_gram70_run40 : Option (Grid 12) := box6980_15_gram70_run40Rows.map Grid.ofRows
private theorem box6980_15_gram70_run40_eq : (box6980_15_gram70_run32.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b462974274329271546142616451725132516521217054604230)) = box6980_15_gram70_run40 := by decide +kernel

private def box6980_15_gram70_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run40.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b4629742743292715461))).map Grid.toRows)
private def box6980_15_gram70_run48 : Option (Grid 12) := box6980_15_gram70_run48Rows.map Grid.ofRows
private theorem box6980_15_gram70_run48_eq : (box6980_15_gram70_run40.bind (run row6980Orientation.signs 8 0x51b6b586b894b194918484539172b4629742743292715461)) = box6980_15_gram70_run48 := by decide +kernel

private def box6980_15_gram70_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram70_run48.bind (run row6980Orientation.signs 4 0x51b6b586b894b194))).map Grid.toRows)
private def box6980_15_gram70_run56 : Option (Grid 12) := box6980_15_gram70_run56Rows.map Grid.ofRows
private theorem box6980_15_gram70_run56_eq : (box6980_15_gram70_run48.bind (run row6980Orientation.signs 4 0x51b6b586b894b194)) = box6980_15_gram70_run56 := by decide +kernel

private theorem box6980_15_gram70_run : box6980_15_gram68_right.bind (run row6980Orientation.signs 60 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a174956486737163706387537653745381537153615364515431) = box6980_15_gram70_run56 :=
  run_from_eq row6980Orientation.signs 8 52 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a174956486737163706387537653745381537153615364515431 box6980_15_gram70_run0_eq (run_from_eq row6980Orientation.signs 8 44 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a1749564867371637063 box6980_15_gram70_run8_eq (run_from_eq row6980Orientation.signs 8 36 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b476 box6980_15_gram70_run16_eq (run_from_eq row6980Orientation.signs 8 28 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a651645172518431 box6980_15_gram70_run24_eq (run_from_eq row6980Orientation.signs 8 20 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b46582659564 box6980_15_gram70_run32_eq (run_from_eq row6980Orientation.signs 8 12 0x51b6b586b894b194918484539172b462974274329271546142616451725132516521217054604230 box6980_15_gram70_run40_eq (run_from_eq row6980Orientation.signs 8 4 0x51b6b586b894b194918484539172b4629742743292715461 box6980_15_gram70_run48_eq (box6980_15_gram70_run56_eq)))))))

def box6980_15_gram70 : Tree 12 := .close 60 0x51b6b586b894b194918484539172b46297427432927154614261645172513251652121705460423064ba84b94298b2869785b465826595645072547192713261a6516451725184316031652197808270217064ba84b9b47697859285a574a174956486737163706387537653745381537153615364515431
private theorem box6980_15_gram70_checked : box6980_15_gram70.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram68_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram70_run (by decide +kernel)

def box6980_15_gram68 : Tree 12 := .split 12 0xa651a570a071a041a174b470743054109143904390414031 3 5 (-89042814089373) box6980_15_gram69 box6980_15_gram70
private theorem box6980_15_gram68_checked : box6980_15_gram68.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram68_run box6980_15_gram68_left_eq box6980_15_gram68_right_eq box6980_15_gram69_checked box6980_15_gram70_checked

def box6980_15_gram60 : Tree 12 := .split 29 0x71637063938696855072b06254717651725165212170b386b28671637063b562b15276517251652182702170b586867371637063615376517251 3 4 (50928217492741) box6980_15_gram61 box6980_15_gram68
theorem box6980_15_gram60_checked : box6980_15_gram60.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram60_run box6980_15_gram60_left_eq box6980_15_gram60_right_eq box6980_15_gram61_checked box6980_15_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
