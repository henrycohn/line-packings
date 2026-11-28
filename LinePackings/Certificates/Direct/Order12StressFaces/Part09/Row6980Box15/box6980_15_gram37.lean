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
private def box6980_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram36_left.bind (run row6980Orientation.signs 8 0x7251652182702170b06272512170b286968572516521827021707251217086737063815376517251))).map Grid.toRows)
private def box6980_15_gram37_run0 : Option (Grid 12) := box6980_15_gram37_run0Rows.map Grid.ofRows
private theorem box6980_15_gram37_run0_eq : (box6980_15_gram36_left.bind (run row6980Orientation.signs 8 0x7251652182702170b06272512170b286968572516521827021707251217086737063815376517251)) = box6980_15_gram37_run0 := by decide +kernel

private def box6980_15_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram37_run0.bind (run row6980Orientation.signs 8 0x7251652182702170b06272512170b2869685725165218270))).map Grid.toRows)
private def box6980_15_gram37_run8 : Option (Grid 12) := box6980_15_gram37_run8Rows.map Grid.ofRows
private theorem box6980_15_gram37_run8_eq : (box6980_15_gram37_run0.bind (run row6980Orientation.signs 8 0x7251652182702170b06272512170b2869685725165218270)) = box6980_15_gram37_run8 := by decide +kernel

private def box6980_15_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram37_run8.bind (run row6980Orientation.signs 4 0x7251652182702170))).map Grid.toRows)
private def box6980_15_gram37_run16 : Option (Grid 12) := box6980_15_gram37_run16Rows.map Grid.ofRows
private theorem box6980_15_gram37_run16_eq : (box6980_15_gram37_run8.bind (run row6980Orientation.signs 4 0x7251652182702170)) = box6980_15_gram37_run16 := by decide +kernel

private theorem box6980_15_gram37_run : box6980_15_gram36_left.bind (run row6980Orientation.signs 20 0x7251652182702170b06272512170b286968572516521827021707251217086737063815376517251) = box6980_15_gram37_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x7251652182702170b06272512170b286968572516521827021707251217086737063815376517251 box6980_15_gram37_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x7251652182702170b06272512170b2869685725165218270 box6980_15_gram37_run8_eq (box6980_15_gram37_run16_eq))

private def box6980_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram37_run16 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box6980_15_gram37_left : Option (Grid 12) := box6980_15_gram37_leftRows.map Grid.ofRows
private theorem box6980_15_gram37_left_eq : splitChild? row6980Orientation.signs box6980_15_gram37_run16 0 0 3 4 (50928217492741) false = box6980_15_gram37_left := by decide +kernel

private def box6980_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram37_run16 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box6980_15_gram37_right : Option (Grid 12) := box6980_15_gram37_rightRows.map Grid.ofRows
private theorem box6980_15_gram37_right_eq : splitChild? row6980Orientation.signs box6980_15_gram37_run16 0 0 3 4 (50928217492741) true = box6980_15_gram37_right := by decide +kernel

private def box6980_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram37_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_15_gram38_run0 : Option (Grid 12) := box6980_15_gram38_run0Rows.map Grid.ofRows
private theorem box6980_15_gram38_run0_eq : (box6980_15_gram37_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_15_gram38_run0 := by decide +kernel

private theorem box6980_15_gram38_run : box6980_15_gram37_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_15_gram38_run0 :=
  box6980_15_gram38_run0_eq

private def box6980_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram38_run0 0 0 3 5 (-89042814089373) false).map Grid.toRows)
private def box6980_15_gram38_left : Option (Grid 12) := box6980_15_gram38_leftRows.map Grid.ofRows
private theorem box6980_15_gram38_left_eq : splitChild? row6980Orientation.signs box6980_15_gram38_run0 0 0 3 5 (-89042814089373) false = box6980_15_gram38_left := by decide +kernel

private def box6980_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram38_run0 0 0 3 5 (-89042814089373) true).map Grid.toRows)
private def box6980_15_gram38_right : Option (Grid 12) := box6980_15_gram38_rightRows.map Grid.ofRows
private theorem box6980_15_gram38_right_eq : splitChild? row6980Orientation.signs box6980_15_gram38_run0 0 0 3 5 (-89042814089373) true = box6980_15_gram38_right := by decide +kernel

private def box6980_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram38_left.bind (run row6980Orientation.signs 8 0xb162b1522170b2867251a270827042702170b586a07172512170a17471838673716370638753765381536153))).map Grid.toRows)
private def box6980_15_gram39_run0 : Option (Grid 12) := box6980_15_gram39_run0Rows.map Grid.ofRows
private theorem box6980_15_gram39_run0_eq : (box6980_15_gram38_left.bind (run row6980Orientation.signs 8 0xb162b1522170b2867251a270827042702170b586a07172512170a17471838673716370638753765381536153)) = box6980_15_gram39_run0 := by decide +kernel

private def box6980_15_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram39_run0.bind (run row6980Orientation.signs 8 0xb162b1522170b2867251a270827042702170b586a07172512170a174))).map Grid.toRows)
private def box6980_15_gram39_run8 : Option (Grid 12) := box6980_15_gram39_run8Rows.map Grid.ofRows
private theorem box6980_15_gram39_run8_eq : (box6980_15_gram39_run0.bind (run row6980Orientation.signs 8 0xb162b1522170b2867251a270827042702170b586a07172512170a174)) = box6980_15_gram39_run8 := by decide +kernel

private def box6980_15_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram39_run8.bind (run row6980Orientation.signs 6 0xb162b1522170b2867251a270))).map Grid.toRows)
private def box6980_15_gram39_run16 : Option (Grid 12) := box6980_15_gram39_run16Rows.map Grid.ofRows
private theorem box6980_15_gram39_run16_eq : (box6980_15_gram39_run8.bind (run row6980Orientation.signs 6 0xb162b1522170b2867251a270)) = box6980_15_gram39_run16 := by decide +kernel

private theorem box6980_15_gram39_run : box6980_15_gram38_left.bind (run row6980Orientation.signs 22 0xb162b1522170b2867251a270827042702170b586a07172512170a17471838673716370638753765381536153) = box6980_15_gram39_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0xb162b1522170b2867251a270827042702170b586a07172512170a17471838673716370638753765381536153 box6980_15_gram39_run0_eq (run_from_eq row6980Orientation.signs 8 6 0xb162b1522170b2867251a270827042702170b586a07172512170a174 box6980_15_gram39_run8_eq (box6980_15_gram39_run16_eq))

private def box6980_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram39_run16 0 0 1 5 (-21839760625736) false).map Grid.toRows)
private def box6980_15_gram39_left : Option (Grid 12) := box6980_15_gram39_leftRows.map Grid.ofRows
private theorem box6980_15_gram39_left_eq : splitChild? row6980Orientation.signs box6980_15_gram39_run16 0 0 1 5 (-21839760625736) false = box6980_15_gram39_left := by decide +kernel

private def box6980_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram39_run16 0 0 1 5 (-21839760625736) true).map Grid.toRows)
private def box6980_15_gram39_right : Option (Grid 12) := box6980_15_gram39_rightRows.map Grid.ofRows
private theorem box6980_15_gram39_right_eq : splitChild? row6980Orientation.signs box6980_15_gram39_run16 0 0 1 5 (-21839760625736) true = box6980_15_gram39_right := by decide +kernel

private def box6980_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram39_left.bind (run row6980Orientation.signs 7 0x7251217032618153b56272516521))).map Grid.toRows)
private def box6980_15_gram40_run0 : Option (Grid 12) := box6980_15_gram40_run0Rows.map Grid.ofRows
private theorem box6980_15_gram40_run0_eq : (box6980_15_gram39_left.bind (run row6980Orientation.signs 7 0x7251217032618153b56272516521)) = box6980_15_gram40_run0 := by decide +kernel

private theorem box6980_15_gram40_run : box6980_15_gram39_left.bind (run row6980Orientation.signs 7 0x7251217032618153b56272516521) = box6980_15_gram40_run0 :=
  box6980_15_gram40_run0_eq

private def box6980_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram40_run0 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram40_left : Option (Grid 12) := box6980_15_gram40_leftRows.map Grid.ofRows
private theorem box6980_15_gram40_left_eq : splitChild? row6980Orientation.signs box6980_15_gram40_run0 0 0 3 4 (40402294723171) false = box6980_15_gram40_left := by decide +kernel

private def box6980_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram40_run0 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram40_right : Option (Grid 12) := box6980_15_gram40_rightRows.map Grid.ofRows
private theorem box6980_15_gram40_right_eq : splitChild? row6980Orientation.signs box6980_15_gram40_run0 0 0 3 4 (40402294723171) true = box6980_15_gram40_right := by decide +kernel

private def box6980_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram40_left.bind (run row6980Orientation.signs 8 0xa870a086a870a861a6515486a571a0716430a17474838431743154314031))).map Grid.toRows)
private def box6980_15_gram41_run0 : Option (Grid 12) := box6980_15_gram41_run0Rows.map Grid.ofRows
private theorem box6980_15_gram41_run0_eq : (box6980_15_gram40_left.bind (run row6980Orientation.signs 8 0xa870a086a870a861a6515486a571a0716430a17474838431743154314031)) = box6980_15_gram41_run0 := by decide +kernel

private def box6980_15_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram41_run0.bind (run row6980Orientation.signs 7 0xa870a086a870a861a6515486a571))).map Grid.toRows)
private def box6980_15_gram41_run8 : Option (Grid 12) := box6980_15_gram41_run8Rows.map Grid.ofRows
private theorem box6980_15_gram41_run8_eq : (box6980_15_gram41_run0.bind (run row6980Orientation.signs 7 0xa870a086a870a861a6515486a571)) = box6980_15_gram41_run8 := by decide +kernel

private theorem box6980_15_gram41_run : box6980_15_gram40_left.bind (run row6980Orientation.signs 15 0xa870a086a870a861a6515486a571a0716430a17474838431743154314031) = box6980_15_gram41_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0xa870a086a870a861a6515486a571a0716430a17474838431743154314031 box6980_15_gram41_run0_eq (box6980_15_gram41_run8_eq)

private def box6980_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram41_run8 0 0 3 5 (-94510833377260) false).map Grid.toRows)
private def box6980_15_gram41_left : Option (Grid 12) := box6980_15_gram41_leftRows.map Grid.ofRows
private theorem box6980_15_gram41_left_eq : splitChild? row6980Orientation.signs box6980_15_gram41_run8 0 0 3 5 (-94510833377260) false = box6980_15_gram41_left := by decide +kernel

private def box6980_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram41_run8 0 0 3 5 (-94510833377260) true).map Grid.toRows)
private def box6980_15_gram41_right : Option (Grid 12) := box6980_15_gram41_rightRows.map Grid.ofRows
private theorem box6980_15_gram41_right_eq : splitChild? row6980Orientation.signs box6980_15_gram41_run8 0 0 3 5 (-94510833377260) true = box6980_15_gram41_right := by decide +kernel

private def box6980_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram41_left.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a1747683748371836083867371637063875376537453815361535431))).map Grid.toRows)
private def box6980_15_gram42_run0 : Option (Grid 12) := box6980_15_gram42_run0Rows.map Grid.ofRows
private theorem box6980_15_gram42_run0_eq : (box6980_15_gram41_left.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a1747683748371836083867371637063875376537453815361535431)) = box6980_15_gram42_run0 := by decide +kernel

private def box6980_15_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run0.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a17476837483718360838673))).map Grid.toRows)
private def box6980_15_gram42_run8 : Option (Grid 12) := box6980_15_gram42_run8Rows.map Grid.ofRows
private theorem box6980_15_gram42_run8_eq : (box6980_15_gram42_run0.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a17476837483718360838673)) = box6980_15_gram42_run8 := by decide +kernel

private def box6980_15_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run8.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086))).map Grid.toRows)
private def box6980_15_gram42_run16 : Option (Grid 12) := box6980_15_gram42_run16Rows.map Grid.ofRows
private theorem box6980_15_gram42_run16_eq : (box6980_15_gram42_run8.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086)) = box6980_15_gram42_run16 := by decide +kernel

private def box6980_15_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run16.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b4616451))).map Grid.toRows)
private def box6980_15_gram42_run24 : Option (Grid 12) := box6980_15_gram42_run24Rows.map Grid.ofRows
private theorem box6980_15_gram42_run24_eq : (box6980_15_gram42_run16.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b4616451)) = box6980_15_gram42_run24 := by decide +kernel

private def box6980_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run24.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176))).map Grid.toRows)
private def box6980_15_gram42_run32 : Option (Grid 12) := box6980_15_gram42_run32Rows.map Grid.ofRows
private theorem box6980_15_gram42_run32_eq : (box6980_15_gram42_run24.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176)) = box6980_15_gram42_run32 := by decide +kernel

private def box6980_15_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run32.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a02170))).map Grid.toRows)
private def box6980_15_gram42_run40 : Option (Grid 12) := box6980_15_gram42_run40Rows.map Grid.ofRows
private theorem box6980_15_gram42_run40_eq : (box6980_15_gram42_run32.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a02170)) = box6980_15_gram42_run40 := by decide +kernel

private def box6980_15_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run40.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261))).map Grid.toRows)
private def box6980_15_gram42_run48 : Option (Grid 12) := box6980_15_gram42_run48Rows.map Grid.ofRows
private theorem box6980_15_gram42_run48_eq : (box6980_15_gram42_run40.bind (run row6980Orientation.signs 8 0xa154a573547374a2a372a172a342a271427154614261)) = box6980_15_gram42_run48 := by decide +kernel

private def box6980_15_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram42_run48.bind (run row6980Orientation.signs 3 0xa154a5735473))).map Grid.toRows)
private def box6980_15_gram42_run56 : Option (Grid 12) := box6980_15_gram42_run56Rows.map Grid.ofRows
private theorem box6980_15_gram42_run56_eq : (box6980_15_gram42_run48.bind (run row6980Orientation.signs 3 0xa154a5735473)) = box6980_15_gram42_run56 := by decide +kernel

private theorem box6980_15_gram42_run : box6980_15_gram41_left.bind (run row6980Orientation.signs 59 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a1747683748371836083867371637063875376537453815361535431) = box6980_15_gram42_run56 :=
  run_from_eq row6980Orientation.signs 8 51 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a1747683748371836083867371637063875376537453815361535431 box6980_15_gram42_run0_eq (run_from_eq row6980Orientation.signs 8 43 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a17476837483718360838673 box6980_15_gram42_run8_eq (run_from_eq row6980Orientation.signs 8 35 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086 box6980_15_gram42_run16_eq (run_from_eq row6980Orientation.signs 8 27 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b4616451 box6980_15_gram42_run24_eq (run_from_eq row6980Orientation.signs 8 19 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176 box6980_15_gram42_run32_eq (run_from_eq row6980Orientation.signs 8 11 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a02170 box6980_15_gram42_run40_eq (run_from_eq row6980Orientation.signs 8 3 0xa154a573547374a2a372a172a342a271427154614261 box6980_15_gram42_run48_eq (box6980_15_gram42_run56_eq)))))))

def box6980_15_gram42 : Tree 12 := .close 59 0xa154a573547374a2a372a172a342a271427154614261326172513251a541a241652174a0217064ba42a7a2b65486b286a086b476a176b46571a4a1747483a671a071b46164517251843174316031a87082702170a086b176a176a1747683748371836083867371637063875376537453815361535431
private theorem box6980_15_gram42_checked : box6980_15_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram42_run (by decide +kernel)

private def box6980_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram41_right.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a1747483718386737063875376538153715361535031))).map Grid.toRows)
private def box6980_15_gram43_run0 : Option (Grid 12) := box6980_15_gram43_run0Rows.map Grid.ofRows
private theorem box6980_15_gram43_run0_eq : (box6980_15_gram41_right.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a1747483718386737063875376538153715361535031)) = box6980_15_gram43_run0 := by decide +kernel

private def box6980_15_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run0.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a17474837183))).map Grid.toRows)
private def box6980_15_gram43_run8 : Option (Grid 12) := box6980_15_gram43_run8Rows.map Grid.ofRows
private theorem box6980_15_gram43_run8_eq : (box6980_15_gram43_run0.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a17474837183)) = box6980_15_gram43_run8 := by decide +kernel

private def box6980_15_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run8.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a07164517251425132518431743180316031))).map Grid.toRows)
private def box6980_15_gram43_run16 : Option (Grid 12) := box6980_15_gram43_run16Rows.map Grid.ofRows
private theorem box6980_15_gram43_run16_eq : (box6980_15_gram43_run8.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a07164517251425132518431743180316031)) = box6980_15_gram43_run16 := by decide +kernel

private def box6980_15_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run16.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071))).map Grid.toRows)
private def box6980_15_gram43_run24 : Option (Grid 12) := box6980_15_gram43_run24Rows.map Grid.ofRows
private theorem box6980_15_gram43_run24_eq : (box6980_15_gram43_run16.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071)) = box6980_15_gram43_run24 := by decide +kernel

private def box6980_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run24.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465))).map Grid.toRows)
private def box6980_15_gram43_run32 : Option (Grid 12) := box6980_15_gram43_run32Rows.map Grid.ofRows
private theorem box6980_15_gram43_run32_eq : (box6980_15_gram43_run24.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465)) = box6980_15_gram43_run32 := by decide +kernel

private def box6980_15_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run32.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a6516521))).map Grid.toRows)
private def box6980_15_gram43_run40 : Option (Grid 12) := box6980_15_gram43_run40Rows.map Grid.ofRows
private theorem box6980_15_gram43_run40_eq : (box6980_15_gram43_run32.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a6516521)) = box6980_15_gram43_run40 := by decide +kernel

private def box6980_15_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run40.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476))).map Grid.toRows)
private def box6980_15_gram43_run48 : Option (Grid 12) := box6980_15_gram43_run48Rows.map Grid.ofRows
private theorem box6980_15_gram43_run48_eq : (box6980_15_gram43_run40.bind (run row6980Orientation.signs 8 0x51a4a574748354718461546174a064baa086b476)) = box6980_15_gram43_run48 := by decide +kernel

private def box6980_15_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram43_run48.bind (run row6980Orientation.signs 2 0x51a4a574))).map Grid.toRows)
private def box6980_15_gram43_run56 : Option (Grid 12) := box6980_15_gram43_run56Rows.map Grid.ofRows
private theorem box6980_15_gram43_run56_eq : (box6980_15_gram43_run48.bind (run row6980Orientation.signs 2 0x51a4a574)) = box6980_15_gram43_run56 := by decide +kernel

private theorem box6980_15_gram43_run : box6980_15_gram41_right.bind (run row6980Orientation.signs 58 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a1747483718386737063875376538153715361535031) = box6980_15_gram43_run56 :=
  run_from_eq row6980Orientation.signs 8 50 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a1747483718386737063875376538153715361535031 box6980_15_gram43_run0_eq (run_from_eq row6980Orientation.signs 8 42 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a17474837183 box6980_15_gram43_run8_eq (run_from_eq row6980Orientation.signs 8 34 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a07164517251425132518431743180316031 box6980_15_gram43_run16_eq (run_from_eq row6980Orientation.signs 8 26 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071 box6980_15_gram43_run24_eq (run_from_eq row6980Orientation.signs 8 18 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465 box6980_15_gram43_run32_eq (run_from_eq row6980Orientation.signs 8 10 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a6516521 box6980_15_gram43_run40_eq (run_from_eq row6980Orientation.signs 8 2 0x51a4a574748354718461546174a064baa086b476 box6980_15_gram43_run48_eq (box6980_15_gram43_run56_eq)))))))

def box6980_15_gram43 : Tree 12 := .close 58 0x51a4a574748354718461546174a064baa086b476a176a05440637653a5715461a651652174a0a870217064ba5486a086b476b465a17474837653b562b432a671a571a071645172514251325184317431803160316521a87021704230b376a1747483718386737063875376538153715361535031
private theorem box6980_15_gram43_checked : box6980_15_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram43_run (by decide +kernel)

def box6980_15_gram41 : Tree 12 := .split 15 0xa870a086a870a861a6515486a571a0716430a17474838431743154314031 3 5 (-94510833377260) box6980_15_gram42 box6980_15_gram43
private theorem box6980_15_gram41_checked : box6980_15_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram41_run box6980_15_gram41_left_eq box6980_15_gram41_right_eq box6980_15_gram42_checked box6980_15_gram43_checked

private def box6980_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram40_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b462b4516451543142305486b1a4a174748384314031))).map Grid.toRows)
private def box6980_15_gram44_run0 : Option (Grid 12) := box6980_15_gram44_run0Rows.map Grid.ofRows
private theorem box6980_15_gram44_run0_eq : (box6980_15_gram40_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b462b4516451543142305486b1a4a174748384314031)) = box6980_15_gram44_run0 := by decide +kernel

private def box6980_15_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram44_run0.bind (run row6980Orientation.signs 6 0x54b6b586b894b462b4516451))).map Grid.toRows)
private def box6980_15_gram44_run8 : Option (Grid 12) := box6980_15_gram44_run8Rows.map Grid.ofRows
private theorem box6980_15_gram44_run8_eq : (box6980_15_gram44_run0.bind (run row6980Orientation.signs 6 0x54b6b586b894b462b4516451)) = box6980_15_gram44_run8 := by decide +kernel

private theorem box6980_15_gram44_run : box6980_15_gram40_right.bind (run row6980Orientation.signs 14 0x54b6b586b894b462b4516451543142305486b1a4a174748384314031) = box6980_15_gram44_run8 :=
  run_from_eq row6980Orientation.signs 8 6 0x54b6b586b894b462b4516451543142305486b1a4a174748384314031 box6980_15_gram44_run0_eq (box6980_15_gram44_run8_eq)

def box6980_15_gram44 : Tree 12 := .close 14 0x54b6b586b894b462b4516451543142305486b1a4a174748384314031
private theorem box6980_15_gram44_checked : box6980_15_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram44_run (by decide +kernel)

def box6980_15_gram40 : Tree 12 := .split 7 0x7251217032618153b56272516521 3 4 (40402294723171) box6980_15_gram41 box6980_15_gram44
private theorem box6980_15_gram40_checked : box6980_15_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram40_run box6980_15_gram40_left_eq box6980_15_gram40_right_eq box6980_15_gram41_checked box6980_15_gram44_checked

private def box6980_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram39_right.bind (run row6980Orientation.signs 8 0xb1658673b562a571326176516521742121704230b2867163706332617651725160316521827021707163715361537251))).map Grid.toRows)
private def box6980_15_gram45_run0 : Option (Grid 12) := box6980_15_gram45_run0Rows.map Grid.ofRows
private theorem box6980_15_gram45_run0_eq : (box6980_15_gram39_right.bind (run row6980Orientation.signs 8 0xb1658673b562a571326176516521742121704230b2867163706332617651725160316521827021707163715361537251)) = box6980_15_gram45_run0 := by decide +kernel

private def box6980_15_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram45_run0.bind (run row6980Orientation.signs 8 0xb1658673b562a571326176516521742121704230b28671637063326176517251))).map Grid.toRows)
private def box6980_15_gram45_run8 : Option (Grid 12) := box6980_15_gram45_run8Rows.map Grid.ofRows
private theorem box6980_15_gram45_run8_eq : (box6980_15_gram45_run0.bind (run row6980Orientation.signs 8 0xb1658673b562a571326176516521742121704230b28671637063326176517251)) = box6980_15_gram45_run8 := by decide +kernel

private def box6980_15_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram45_run8.bind (run row6980Orientation.signs 8 0xb1658673b562a5713261765165217421))).map Grid.toRows)
private def box6980_15_gram45_run16 : Option (Grid 12) := box6980_15_gram45_run16Rows.map Grid.ofRows
private theorem box6980_15_gram45_run16_eq : (box6980_15_gram45_run8.bind (run row6980Orientation.signs 8 0xb1658673b562a5713261765165217421)) = box6980_15_gram45_run16 := by decide +kernel

private theorem box6980_15_gram45_run : box6980_15_gram39_right.bind (run row6980Orientation.signs 24 0xb1658673b562a571326176516521742121704230b2867163706332617651725160316521827021707163715361537251) = box6980_15_gram45_run16 :=
  run_from_eq row6980Orientation.signs 8 16 0xb1658673b562a571326176516521742121704230b2867163706332617651725160316521827021707163715361537251 box6980_15_gram45_run0_eq (run_from_eq row6980Orientation.signs 8 8 0xb1658673b562a571326176516521742121704230b28671637063326176517251 box6980_15_gram45_run8_eq (box6980_15_gram45_run16_eq))

private def box6980_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram45_run16 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram45_left : Option (Grid 12) := box6980_15_gram45_leftRows.map Grid.ofRows
private theorem box6980_15_gram45_left_eq : splitChild? row6980Orientation.signs box6980_15_gram45_run16 0 0 3 4 (40402294723171) false = box6980_15_gram45_left := by decide +kernel

private def box6980_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram45_run16 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram45_right : Option (Grid 12) := box6980_15_gram45_rightRows.map Grid.ofRows
private theorem box6980_15_gram45_right_eq : splitChild? row6980Orientation.signs box6980_15_gram45_run16 0 0 3 4 (40402294723171) true = box6980_15_gram45_right := by decide +kernel

private def box6980_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram45_left.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230b1a4a174b46164517431543140316430))).map Grid.toRows)
private def box6980_15_gram46_run0 : Option (Grid 12) := box6980_15_gram46_run0Rows.map Grid.ofRows
private theorem box6980_15_gram46_run0_eq : (box6980_15_gram45_left.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230b1a4a174b46164517431543140316430)) = box6980_15_gram46_run0 := by decide +kernel

private def box6980_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run0.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230))).map Grid.toRows)
private def box6980_15_gram46_run8 : Option (Grid 12) := box6980_15_gram46_run8Rows.map Grid.ofRows
private theorem box6980_15_gram46_run8_eq : (box6980_15_gram46_run0.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230)) = box6980_15_gram46_run8 := by decide +kernel

private def box6980_15_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run8.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1))).map Grid.toRows)
private def box6980_15_gram46_run16 : Option (Grid 12) := box6980_15_gram46_run16Rows.map Grid.ofRows
private theorem box6980_15_gram46_run16_eq : (box6980_15_gram46_run8.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1)) = box6980_15_gram46_run16 := by decide +kernel

private def box6980_15_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run16.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071))).map Grid.toRows)
private def box6980_15_gram46_run24 : Option (Grid 12) := box6980_15_gram46_run24Rows.map Grid.ofRows
private theorem box6980_15_gram46_run24_eq : (box6980_15_gram46_run16.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071)) = box6980_15_gram46_run24 := by decide +kernel

private def box6980_15_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run24.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461))).map Grid.toRows)
private def box6980_15_gram46_run32 : Option (Grid 12) := box6980_15_gram46_run32Rows.map Grid.ofRows
private theorem box6980_15_gram46_run32_eq : (box6980_15_gram46_run24.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461)) = box6980_15_gram46_run32 := by decide +kernel

private def box6980_15_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run32.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0))).map Grid.toRows)
private def box6980_15_gram46_run40 : Option (Grid 12) := box6980_15_gram46_run40Rows.map Grid.ofRows
private theorem box6980_15_gram46_run40_eq : (box6980_15_gram46_run32.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0)) = box6980_15_gram46_run40 := by decide +kernel

private def box6980_15_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run40.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194))).map Grid.toRows)
private def box6980_15_gram46_run48 : Option (Grid 12) := box6980_15_gram46_run48Rows.map Grid.ofRows
private theorem box6980_15_gram46_run48_eq : (box6980_15_gram46_run40.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194)) = box6980_15_gram46_run48 := by decide +kernel

private def box6980_15_gram46_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run48.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a271))).map Grid.toRows)
private def box6980_15_gram46_run56 : Option (Grid 12) := box6980_15_gram46_run56Rows.map Grid.ofRows
private theorem box6980_15_gram46_run56_eq : (box6980_15_gram46_run48.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a271)) = box6980_15_gram46_run56 := by decide +kernel

private def box6980_15_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run56.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164ba))).map Grid.toRows)
private def box6980_15_gram46_run64 : Option (Grid 12) := box6980_15_gram46_run64Rows.map Grid.ofRows
private theorem box6980_15_gram46_run64_eq : (box6980_15_gram46_run56.bind (run row6980Orientation.signs 8 0xb194b462b152b2a1b571a271b5614261b72164ba)) = box6980_15_gram46_run64 := by decide +kernel

private def box6980_15_gram46_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram46_run64.bind (run row6980Orientation.signs 2 0xb194b462))).map Grid.toRows)
private def box6980_15_gram46_run72 : Option (Grid 12) := box6980_15_gram46_run72Rows.map Grid.ofRows
private theorem box6980_15_gram46_run72_eq : (box6980_15_gram46_run64.bind (run row6980Orientation.signs 2 0xb194b462)) = box6980_15_gram46_run72 := by decide +kernel

private theorem box6980_15_gram46_run : box6980_15_gram45_left.bind (run row6980Orientation.signs 74 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230b1a4a174b46164517431543140316430) = box6980_15_gram46_run72 :=
  run_from_eq row6980Orientation.signs 8 66 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230b1a4a174b46164517431543140316430 box6980_15_gram46_run0_eq (run_from_eq row6980Orientation.signs 8 58 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230 box6980_15_gram46_run8_eq (run_from_eq row6980Orientation.signs 8 50 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1 box6980_15_gram46_run16_eq (run_from_eq row6980Orientation.signs 8 42 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071 box6980_15_gram46_run24_eq (run_from_eq row6980Orientation.signs 8 34 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461 box6980_15_gram46_run32_eq (run_from_eq row6980Orientation.signs 8 26 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0 box6980_15_gram46_run40_eq (run_from_eq row6980Orientation.signs 8 18 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194 box6980_15_gram46_run48_eq (run_from_eq row6980Orientation.signs 8 10 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a271 box6980_15_gram46_run56_eq (run_from_eq row6980Orientation.signs 8 2 0xb194b462b152b2a1b571a271b5614261b72164ba box6980_15_gram46_run64_eq (box6980_15_gram46_run72_eq)))))))))

def box6980_15_gram46 : Tree 12 := .close 74 0xb194b462b152b2a1b571a271b5614261b72164baa2b6b165b194b462a142b5a1a571a2714261a6514251643064baa2b6b476b194a174406374539143a5715461a65174a0643064baa086b465a174746340635461a65174a0a87064baa0869381a571a071a651a870b465a174a8739143a372b5a1a571a271a071a2517421542164304230b1a4a174b46164517431543140316430
private theorem box6980_15_gram46_checked : box6980_15_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram46_run (by decide +kernel)

private def box6980_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram45_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b462b451645142518431543154214230))).map Grid.toRows)
private def box6980_15_gram47_run0 : Option (Grid 12) := box6980_15_gram47_run0Rows.map Grid.ofRows
private theorem box6980_15_gram47_run0_eq : (box6980_15_gram45_right.bind (run row6980Orientation.signs 8 0x54b6b586b894b462b451645142518431543154214230)) = box6980_15_gram47_run0 := by decide +kernel

private def box6980_15_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram47_run0.bind (run row6980Orientation.signs 3 0x54b6b586b894))).map Grid.toRows)
private def box6980_15_gram47_run8 : Option (Grid 12) := box6980_15_gram47_run8Rows.map Grid.ofRows
private theorem box6980_15_gram47_run8_eq : (box6980_15_gram47_run0.bind (run row6980Orientation.signs 3 0x54b6b586b894)) = box6980_15_gram47_run8 := by decide +kernel

private theorem box6980_15_gram47_run : box6980_15_gram45_right.bind (run row6980Orientation.signs 11 0x54b6b586b894b462b451645142518431543154214230) = box6980_15_gram47_run8 :=
  run_from_eq row6980Orientation.signs 8 3 0x54b6b586b894b462b451645142518431543154214230 box6980_15_gram47_run0_eq (box6980_15_gram47_run8_eq)

def box6980_15_gram47 : Tree 12 := .close 11 0x54b6b586b894b462b451645142518431543154214230
private theorem box6980_15_gram47_checked : box6980_15_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram47_run (by decide +kernel)

def box6980_15_gram45 : Tree 12 := .split 24 0xb1658673b562a571326176516521742121704230b2867163706332617651725160316521827021707163715361537251 3 4 (40402294723171) box6980_15_gram46 box6980_15_gram47
private theorem box6980_15_gram45_checked : box6980_15_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram45_run box6980_15_gram45_left_eq box6980_15_gram45_right_eq box6980_15_gram46_checked box6980_15_gram47_checked

def box6980_15_gram39 : Tree 12 := .split 22 0xb162b1522170b2867251a270827042702170b586a07172512170a17471838673716370638753765381536153 1 5 (-21839760625736) box6980_15_gram40 box6980_15_gram45
private theorem box6980_15_gram39_checked : box6980_15_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram39_run box6980_15_gram39_left_eq box6980_15_gram39_right_eq box6980_15_gram40_checked box6980_15_gram45_checked

private def box6980_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram38_right.bind (run row6980Orientation.signs 8 0x91439381b586b286867376539143652182702170706387537653815371536153))).map Grid.toRows)
private def box6980_15_gram48_run0 : Option (Grid 12) := box6980_15_gram48_run0Rows.map Grid.ofRows
private theorem box6980_15_gram48_run0_eq : (box6980_15_gram38_right.bind (run row6980Orientation.signs 8 0x91439381b586b286867376539143652182702170706387537653815371536153)) = box6980_15_gram48_run0 := by decide +kernel

private def box6980_15_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram48_run0.bind (run row6980Orientation.signs 8 0x91439381b586b2868673765391436521))).map Grid.toRows)
private def box6980_15_gram48_run8 : Option (Grid 12) := box6980_15_gram48_run8Rows.map Grid.ofRows
private theorem box6980_15_gram48_run8_eq : (box6980_15_gram48_run0.bind (run row6980Orientation.signs 8 0x91439381b586b2868673765391436521)) = box6980_15_gram48_run8 := by decide +kernel

private theorem box6980_15_gram48_run : box6980_15_gram38_right.bind (run row6980Orientation.signs 16 0x91439381b586b286867376539143652182702170706387537653815371536153) = box6980_15_gram48_run8 :=
  run_from_eq row6980Orientation.signs 8 8 0x91439381b586b286867376539143652182702170706387537653815371536153 box6980_15_gram48_run0_eq (box6980_15_gram48_run8_eq)

private def box6980_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram48_run8 0 0 1 5 (-21839760625736) false).map Grid.toRows)
private def box6980_15_gram48_left : Option (Grid 12) := box6980_15_gram48_leftRows.map Grid.ofRows
private theorem box6980_15_gram48_left_eq : splitChild? row6980Orientation.signs box6980_15_gram48_run8 0 0 1 5 (-21839760625736) false = box6980_15_gram48_left := by decide +kernel

private def box6980_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram48_run8 0 0 1 5 (-21839760625736) true).map Grid.toRows)
private def box6980_15_gram48_right : Option (Grid 12) := box6980_15_gram48_rightRows.map Grid.ofRows
private theorem box6980_15_gram48_right_eq : splitChild? row6980Orientation.signs box6980_15_gram48_run8 0 0 1 5 (-21839760625736) true = box6980_15_gram48_right := by decide +kernel

private def box6980_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram48_left.bind (run row6980Orientation.signs 8 0xb0627251325165212170706381537153))).map Grid.toRows)
private def box6980_15_gram49_run0 : Option (Grid 12) := box6980_15_gram49_run0Rows.map Grid.ofRows
private theorem box6980_15_gram49_run0_eq : (box6980_15_gram48_left.bind (run row6980Orientation.signs 8 0xb0627251325165212170706381537153)) = box6980_15_gram49_run0 := by decide +kernel

private theorem box6980_15_gram49_run : box6980_15_gram48_left.bind (run row6980Orientation.signs 8 0xb0627251325165212170706381537153) = box6980_15_gram49_run0 :=
  box6980_15_gram49_run0_eq

private def box6980_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram49_run0 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram49_left : Option (Grid 12) := box6980_15_gram49_leftRows.map Grid.ofRows
private theorem box6980_15_gram49_left_eq : splitChild? row6980Orientation.signs box6980_15_gram49_run0 0 0 3 4 (40402294723171) false = box6980_15_gram49_left := by decide +kernel

private def box6980_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram49_run0 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram49_right : Option (Grid 12) := box6980_15_gram49_rightRows.map Grid.ofRows
private theorem box6980_15_gram49_right_eq : splitChild? row6980Orientation.signs box6980_15_gram49_run0 0 0 3 4 (40402294723171) true = box6980_15_gram49_right := by decide +kernel

private def box6980_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram49_left.bind (run row6980Orientation.signs 5 0x42308431743154314031))).map Grid.toRows)
private def box6980_15_gram50_run0 : Option (Grid 12) := box6980_15_gram50_run0Rows.map Grid.ofRows
private theorem box6980_15_gram50_run0_eq : (box6980_15_gram49_left.bind (run row6980Orientation.signs 5 0x42308431743154314031)) = box6980_15_gram50_run0 := by decide +kernel

private theorem box6980_15_gram50_run : box6980_15_gram49_left.bind (run row6980Orientation.signs 5 0x42308431743154314031) = box6980_15_gram50_run0 :=
  box6980_15_gram50_run0_eq

private def box6980_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram50_run0 0 0 3 5 (-83574794801487) false).map Grid.toRows)
private def box6980_15_gram50_left : Option (Grid 12) := box6980_15_gram50_leftRows.map Grid.ofRows
private theorem box6980_15_gram50_left_eq : splitChild? row6980Orientation.signs box6980_15_gram50_run0 0 0 3 5 (-83574794801487) false = box6980_15_gram50_left := by decide +kernel

private def box6980_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram50_run0 0 0 3 5 (-83574794801487) true).map Grid.toRows)
private def box6980_15_gram50_right : Option (Grid 12) := box6980_15_gram50_rightRows.map Grid.ofRows
private theorem box6980_15_gram50_right_eq : splitChild? row6980Orientation.signs box6980_15_gram50_run0 0 0 3 5 (-83574794801487) true = box6980_15_gram50_right := by decide +kernel

private def box6980_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram50_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a1747483718386737063875376538153715361535431))).map Grid.toRows)
private def box6980_15_gram51_run0 : Option (Grid 12) := box6980_15_gram51_run0Rows.map Grid.ofRows
private theorem box6980_15_gram51_run0_eq : (box6980_15_gram50_left.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a1747483718386737063875376538153715361535431)) = box6980_15_gram51_run0 := by decide +kernel

private def box6980_15_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a17474837183))).map Grid.toRows)
private def box6980_15_gram51_run8 : Option (Grid 12) := box6980_15_gram51_run8Rows.map Grid.ofRows
private theorem box6980_15_gram51_run8_eq : (box6980_15_gram51_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a17474837183)) = box6980_15_gram51_run8 := by decide +kernel

private def box6980_15_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a07172513251))).map Grid.toRows)
private def box6980_15_gram51_run16 : Option (Grid 12) := box6980_15_gram51_run16Rows.map Grid.ofRows
private theorem box6980_15_gram51_run16_eq : (box6980_15_gram51_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a07172513251)) = box6980_15_gram51_run16 := by decide +kernel

private def box6980_15_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143))).map Grid.toRows)
private def box6980_15_gram51_run24 : Option (Grid 12) := box6980_15_gram51_run24Rows.map Grid.ofRows
private theorem box6980_15_gram51_run24_eq : (box6980_15_gram51_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143)) = box6980_15_gram51_run24 := by decide +kernel

private def box6980_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a27082702170))).map Grid.toRows)
private def box6980_15_gram51_run32 : Option (Grid 12) := box6980_15_gram51_run32Rows.map Grid.ofRows
private theorem box6980_15_gram51_run32_eq : (box6980_15_gram51_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a27082702170)) = box6980_15_gram51_run32 := by decide +kernel

private def box6980_15_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run32.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476))).map Grid.toRows)
private def box6980_15_gram51_run40 : Option (Grid 12) := box6980_15_gram51_run40Rows.map Grid.ofRows
private theorem box6980_15_gram51_run40_eq : (box6980_15_gram51_run32.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476)) = box6980_15_gram51_run40 := by decide +kernel

private def box6980_15_gram51_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run40.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a1747463))).map Grid.toRows)
private def box6980_15_gram51_run48 : Option (Grid 12) := box6980_15_gram51_run48Rows.map Grid.ofRows
private theorem box6980_15_gram51_run48_eq : (box6980_15_gram51_run40.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a1747463)) = box6980_15_gram51_run48 := by decide +kernel

private def box6980_15_gram51_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run48.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a27142616521217064304230))).map Grid.toRows)
private def box6980_15_gram51_run56 : Option (Grid 12) := box6980_15_gram51_run56Rows.map Grid.ofRows
private theorem box6980_15_gram51_run56_eq : (box6980_15_gram51_run48.bind (run row6980Orientation.signs 8 0x21b6b2a4b194a27474637653b462b2a1a27142616521217064304230)) = box6980_15_gram51_run56 := by decide +kernel

private def box6980_15_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram51_run56.bind (run row6980Orientation.signs 6 0x21b6b2a4b194a27474637653))).map Grid.toRows)
private def box6980_15_gram51_run64 : Option (Grid 12) := box6980_15_gram51_run64Rows.map Grid.ofRows
private theorem box6980_15_gram51_run64_eq : (box6980_15_gram51_run56.bind (run row6980Orientation.signs 6 0x21b6b2a4b194a27474637653)) = box6980_15_gram51_run64 := by decide +kernel

private theorem box6980_15_gram51_run : box6980_15_gram50_left.bind (run row6980Orientation.signs 70 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a1747483718386737063875376538153715361535431) = box6980_15_gram51_run64 :=
  run_from_eq row6980Orientation.signs 8 62 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a1747483718386737063875376538153715361535431 box6980_15_gram51_run0_eq (run_from_eq row6980Orientation.signs 8 54 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a17474837183 box6980_15_gram51_run8_eq (run_from_eq row6980Orientation.signs 8 46 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a07172513251 box6980_15_gram51_run16_eq (run_from_eq row6980Orientation.signs 8 38 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143 box6980_15_gram51_run24_eq (run_from_eq row6980Orientation.signs 8 30 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a27082702170 box6980_15_gram51_run32_eq (run_from_eq row6980Orientation.signs 8 22 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476 box6980_15_gram51_run40_eq (run_from_eq row6980Orientation.signs 8 14 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a1747463 box6980_15_gram51_run48_eq (run_from_eq row6980Orientation.signs 8 6 0x21b6b2a4b194a27474637653b462b2a1a27142616521217064304230 box6980_15_gram51_run56_eq (box6980_15_gram51_run64_eq))))))))

def box6980_15_gram51 : Tree 12 := .close 70 0x21b6b2a4b194a27474637653b462b2a1a2714261652121706430423064baa2b6b286b476b7a4b194a174746342634063765372513251652164bab476b465a651b45164515421a270827021704230b786b165b1a4a174748376539143b562b162b152b432a571a071725132518431743165212170b376a1747483718386737063875376538153715361535431
private theorem box6980_15_gram51_checked : box6980_15_gram51.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram51_run (by decide +kernel)

private def box6980_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram50_right.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a1747483867370638753765381537153615360525031))).map Grid.toRows)
private def box6980_15_gram52_run0 : Option (Grid 12) := box6980_15_gram52_run0Rows.map Grid.ofRows
private theorem box6980_15_gram52_run0_eq : (box6980_15_gram50_right.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a1747483867370638753765381537153615360525031)) = box6980_15_gram52_run0 := by decide +kernel

private def box6980_15_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram52_run0.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a17474838673))).map Grid.toRows)
private def box6980_15_gram52_run8 : Option (Grid 12) := box6980_15_gram52_run8Rows.map Grid.ofRows
private theorem box6980_15_gram52_run8_eq : (box6980_15_gram52_run0.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a17474838673)) = box6980_15_gram52_run8 := by decide +kernel

private def box6980_15_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram52_run8.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a571725142513251))).map Grid.toRows)
private def box6980_15_gram52_run16 : Option (Grid 12) := box6980_15_gram52_run16Rows.map Grid.ofRows
private theorem box6980_15_gram52_run16_eq : (box6980_15_gram52_run8.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a571725142513251)) = box6980_15_gram52_run16 := by decide +kernel

private def box6980_15_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram52_run16.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786))).map Grid.toRows)
private def box6980_15_gram52_run24 : Option (Grid 12) := box6980_15_gram52_run24Rows.map Grid.ofRows
private theorem box6980_15_gram52_run24_eq : (box6980_15_gram52_run16.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786)) = box6980_15_gram52_run24 := by decide +kernel

private def box6980_15_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram52_run24.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162))).map Grid.toRows)
private def box6980_15_gram52_run32 : Option (Grid 12) := box6980_15_gram52_run32Rows.map Grid.ofRows
private theorem box6980_15_gram52_run32_eq : (box6980_15_gram52_run24.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162)) = box6980_15_gram52_run32 := by decide +kernel

private def box6980_15_gram52_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram52_run32.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b4625461))).map Grid.toRows)
private def box6980_15_gram52_run40 : Option (Grid 12) := box6980_15_gram52_run40Rows.map Grid.ofRows
private theorem box6980_15_gram52_run40_eq : (box6980_15_gram52_run32.bind (run row6980Orientation.signs 8 0xb586b894b462b56184614261b251b194b56442636153b543b4625461)) = box6980_15_gram52_run40 := by decide +kernel

private def box6980_15_gram52_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram52_run40.bind (run row6980Orientation.signs 6 0xb586b894b462b56184614261))).map Grid.toRows)
private def box6980_15_gram52_run48 : Option (Grid 12) := box6980_15_gram52_run48Rows.map Grid.ofRows
private theorem box6980_15_gram52_run48_eq : (box6980_15_gram52_run40.bind (run row6980Orientation.signs 6 0xb586b894b462b56184614261)) = box6980_15_gram52_run48 := by decide +kernel

private theorem box6980_15_gram52_run : box6980_15_gram50_right.bind (run row6980Orientation.signs 54 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a1747483867370638753765381537153615360525031) = box6980_15_gram52_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a1747483867370638753765381537153615360525031 box6980_15_gram52_run0_eq (run_from_eq row6980Orientation.signs 8 38 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a17474838673 box6980_15_gram52_run8_eq (run_from_eq row6980Orientation.signs 8 30 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a571725142513251 box6980_15_gram52_run16_eq (run_from_eq row6980Orientation.signs 8 22 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786 box6980_15_gram52_run24_eq (run_from_eq row6980Orientation.signs 8 14 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162 box6980_15_gram52_run32_eq (run_from_eq row6980Orientation.signs 8 6 0xb586b894b462b56184614261b251b194b56442636153b543b4625461 box6980_15_gram52_run40_eq (box6980_15_gram52_run48_eq))))))

def box6980_15_gram52 : Tree 12 := .close 54 0xb586b894b462b56184614261b251b194b56442636153b543b462546164bab286b476b36576536453b543b162b432a65164516521542121704230b786b3659143b562b152a5717251425132518431652182702170b376a1747483867370638753765381537153615360525031
private theorem box6980_15_gram52_checked : box6980_15_gram52.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram52_run (by decide +kernel)

def box6980_15_gram50 : Tree 12 := .split 5 0x42308431743154314031 3 5 (-83574794801487) box6980_15_gram51 box6980_15_gram52
private theorem box6980_15_gram50_checked : box6980_15_gram50.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram50_run box6980_15_gram50_left_eq box6980_15_gram50_right_eq box6980_15_gram51_checked box6980_15_gram52_checked

private def box6980_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram49_right.bind (run row6980Orientation.signs 8 0x64b996859673974395436451b47097859385745395415431403154214230))).map Grid.toRows)
private def box6980_15_gram53_run0 : Option (Grid 12) := box6980_15_gram53_run0Rows.map Grid.ofRows
private theorem box6980_15_gram53_run0_eq : (box6980_15_gram49_right.bind (run row6980Orientation.signs 8 0x64b996859673974395436451b47097859385745395415431403154214230)) = box6980_15_gram53_run0 := by decide +kernel

private def box6980_15_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram53_run0.bind (run row6980Orientation.signs 7 0x64b996859673974395436451b470))).map Grid.toRows)
private def box6980_15_gram53_run8 : Option (Grid 12) := box6980_15_gram53_run8Rows.map Grid.ofRows
private theorem box6980_15_gram53_run8_eq : (box6980_15_gram53_run0.bind (run row6980Orientation.signs 7 0x64b996859673974395436451b470)) = box6980_15_gram53_run8 := by decide +kernel

private theorem box6980_15_gram53_run : box6980_15_gram49_right.bind (run row6980Orientation.signs 15 0x64b996859673974395436451b47097859385745395415431403154214230) = box6980_15_gram53_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x64b996859673974395436451b47097859385745395415431403154214230 box6980_15_gram53_run0_eq (box6980_15_gram53_run8_eq)

def box6980_15_gram53 : Tree 12 := .close 15 0x64b996859673974395436451b47097859385745395415431403154214230
private theorem box6980_15_gram53_checked : box6980_15_gram53.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram53_run (by decide +kernel)

def box6980_15_gram49 : Tree 12 := .split 8 0xb0627251325165212170706381537153 3 4 (40402294723171) box6980_15_gram50 box6980_15_gram53
private theorem box6980_15_gram49_checked : box6980_15_gram49.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram49_run box6980_15_gram49_left_eq box6980_15_gram49_right_eq box6980_15_gram50_checked box6980_15_gram53_checked

private def box6980_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram48_right.bind (run row6980Orientation.signs 8 0x2170b37676535072b562725132516521217072517063765371536153b162b15250316521))).map Grid.toRows)
private def box6980_15_gram54_run0 : Option (Grid 12) := box6980_15_gram54_run0Rows.map Grid.ofRows
private theorem box6980_15_gram54_run0_eq : (box6980_15_gram48_right.bind (run row6980Orientation.signs 8 0x2170b37676535072b562725132516521217072517063765371536153b162b15250316521)) = box6980_15_gram54_run0 := by decide +kernel

private def box6980_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram54_run0.bind (run row6980Orientation.signs 8 0x2170b37676535072b56272513251652121707251))).map Grid.toRows)
private def box6980_15_gram54_run8 : Option (Grid 12) := box6980_15_gram54_run8Rows.map Grid.ofRows
private theorem box6980_15_gram54_run8_eq : (box6980_15_gram54_run0.bind (run row6980Orientation.signs 8 0x2170b37676535072b56272513251652121707251)) = box6980_15_gram54_run8 := by decide +kernel

private def box6980_15_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram54_run8.bind (run row6980Orientation.signs 2 0x2170b376))).map Grid.toRows)
private def box6980_15_gram54_run16 : Option (Grid 12) := box6980_15_gram54_run16Rows.map Grid.ofRows
private theorem box6980_15_gram54_run16_eq : (box6980_15_gram54_run8.bind (run row6980Orientation.signs 2 0x2170b376)) = box6980_15_gram54_run16 := by decide +kernel

private theorem box6980_15_gram54_run : box6980_15_gram48_right.bind (run row6980Orientation.signs 18 0x2170b37676535072b562725132516521217072517063765371536153b162b15250316521) = box6980_15_gram54_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x2170b37676535072b562725132516521217072517063765371536153b162b15250316521 box6980_15_gram54_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x2170b37676535072b56272513251652121707251 box6980_15_gram54_run8_eq (box6980_15_gram54_run16_eq))

private def box6980_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram54_run16 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram54_left : Option (Grid 12) := box6980_15_gram54_leftRows.map Grid.ofRows
private theorem box6980_15_gram54_left_eq : splitChild? row6980Orientation.signs box6980_15_gram54_run16 0 0 3 4 (40402294723171) false = box6980_15_gram54_left := by decide +kernel

private def box6980_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram54_run16 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram54_right : Option (Grid 12) := box6980_15_gram54_rightRows.map Grid.ofRows
private theorem box6980_15_gram54_right_eq : splitChild? row6980Orientation.signs box6980_15_gram54_run16 0 0 3 4 (40402294723171) true = box6980_15_gram54_right := by decide +kernel

private def box6980_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram54_left.bind (run row6980Orientation.signs 7 0x6430423054104251843154314031))).map Grid.toRows)
private def box6980_15_gram55_run0 : Option (Grid 12) := box6980_15_gram55_run0Rows.map Grid.ofRows
private theorem box6980_15_gram55_run0_eq : (box6980_15_gram54_left.bind (run row6980Orientation.signs 7 0x6430423054104251843154314031)) = box6980_15_gram55_run0 := by decide +kernel

private theorem box6980_15_gram55_run : box6980_15_gram54_left.bind (run row6980Orientation.signs 7 0x6430423054104251843154314031) = box6980_15_gram55_run0 :=
  box6980_15_gram55_run0_eq

private def box6980_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram55_run0 0 0 3 5 (-83574794801487) false).map Grid.toRows)
private def box6980_15_gram55_left : Option (Grid 12) := box6980_15_gram55_leftRows.map Grid.ofRows
private theorem box6980_15_gram55_left_eq : splitChild? row6980Orientation.signs box6980_15_gram55_run0 0 0 3 5 (-83574794801487) false = box6980_15_gram55_left := by decide +kernel

private def box6980_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram55_run0 0 0 3 5 (-83574794801487) true).map Grid.toRows)
private def box6980_15_gram55_right : Option (Grid 12) := box6980_15_gram55_rightRows.map Grid.ofRows
private theorem box6980_15_gram55_right_eq : splitChild? row6980Orientation.signs box6980_15_gram55_run0 0 0 3 5 (-83574794801487) true = box6980_15_gram55_right := by decide +kernel

private def box6980_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram55_left.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a1747483867370638753765374538153715361535431))).map Grid.toRows)
private def box6980_15_gram56_run0 : Option (Grid 12) := box6980_15_gram56_run0Rows.map Grid.ofRows
private theorem box6980_15_gram56_run0_eq : (box6980_15_gram55_left.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a1747483867370638753765374538153715361535431)) = box6980_15_gram56_run0 := by decide +kernel

private def box6980_15_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram56_run0.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a17474838673))).map Grid.toRows)
private def box6980_15_gram56_run8 : Option (Grid 12) := box6980_15_gram56_run8Rows.map Grid.ofRows
private theorem box6980_15_gram56_run8_eq : (box6980_15_gram56_run0.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a17474838673)) = box6980_15_gram56_run8 := by decide +kernel

private def box6980_15_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram56_run8.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a571645172514251325184317431))).map Grid.toRows)
private def box6980_15_gram56_run16 : Option (Grid 12) := box6980_15_gram56_run16Rows.map Grid.ofRows
private theorem box6980_15_gram56_run16_eq : (box6980_15_gram56_run8.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a571645172514251325184317431)) = box6980_15_gram56_run16 := by decide +kernel

private def box6980_15_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram56_run16.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432))).map Grid.toRows)
private def box6980_15_gram56_run24 : Option (Grid 12) := box6980_15_gram56_run24Rows.map Grid.ofRows
private theorem box6980_15_gram56_run24_eq : (box6980_15_gram56_run16.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432)) = box6980_15_gram56_run24 := by decide +kernel

private def box6980_15_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram56_run24.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a65172512170))).map Grid.toRows)
private def box6980_15_gram56_run32 : Option (Grid 12) := box6980_15_gram56_run32Rows.map Grid.ofRows
private theorem box6980_15_gram56_run32_eq : (box6980_15_gram56_run24.bind (run row6980Orientation.signs 8 0x71a474637653a1726521217064baa2b6b4767653b243a65172512170)) = box6980_15_gram56_run32 := by decide +kernel

private def box6980_15_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram56_run32.bind (run row6980Orientation.signs 6 0x71a474637653a17265212170))).map Grid.toRows)
private def box6980_15_gram56_run40 : Option (Grid 12) := box6980_15_gram56_run40Rows.map Grid.ofRows
private theorem box6980_15_gram56_run40_eq : (box6980_15_gram56_run32.bind (run row6980Orientation.signs 6 0x71a474637653a17265212170)) = box6980_15_gram56_run40 := by decide +kernel

private theorem box6980_15_gram56_run : box6980_15_gram55_left.bind (run row6980Orientation.signs 46 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a1747483867370638753765374538153715361535431) = box6980_15_gram56_run40 :=
  run_from_eq row6980Orientation.signs 8 38 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a1747483867370638753765374538153715361535431 box6980_15_gram56_run0_eq (run_from_eq row6980Orientation.signs 8 30 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a17474838673 box6980_15_gram56_run8_eq (run_from_eq row6980Orientation.signs 8 22 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a571645172514251325184317431 box6980_15_gram56_run16_eq (run_from_eq row6980Orientation.signs 8 14 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432 box6980_15_gram56_run24_eq (run_from_eq row6980Orientation.signs 8 6 0x71a474637653a1726521217064baa2b6b4767653b243a65172512170 box6980_15_gram56_run32_eq (box6980_15_gram56_run40_eq)))))

def box6980_15_gram56 : Tree 12 := .close 46 0x71a474637653a1726521217064baa2b6b4767653b243a651725121704230b476b465b365a1747483b562b432b5a1a57164517251425132518431743165212170b786b376b1a4a1747483867370638753765374538153715361535431
private theorem box6980_15_gram56_checked : box6980_15_gram56.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram55_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram56_run (by decide +kernel)

private def box6980_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram55_right.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753765374538153715361536052b4325031))).map Grid.toRows)
private def box6980_15_gram57_run0 : Option (Grid 12) := box6980_15_gram57_run0Rows.map Grid.ofRows
private theorem box6980_15_gram57_run0_eq : (box6980_15_gram55_right.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753765374538153715361536052b4325031)) = box6980_15_gram57_run0 := by decide +kernel

private def box6980_15_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram57_run0.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753))).map Grid.toRows)
private def box6980_15_gram57_run8 : Option (Grid 12) := box6980_15_gram57_run8Rows.map Grid.ofRows
private theorem box6980_15_gram57_run8_eq : (box6980_15_gram57_run0.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753)) = box6980_15_gram57_run8 := by decide +kernel

private def box6980_15_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram57_run8.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b45164517251325184317431652182702170))).map Grid.toRows)
private def box6980_15_gram57_run16 : Option (Grid 12) := box6980_15_gram57_run16Rows.map Grid.ofRows
private theorem box6980_15_gram57_run16_eq : (box6980_15_gram57_run8.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b45164517251325184317431652182702170)) = box6980_15_gram57_run16 := by decide +kernel

private def box6980_15_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram57_run16.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b451))).map Grid.toRows)
private def box6980_15_gram57_run24 : Option (Grid 12) := box6980_15_gram57_run24Rows.map Grid.ofRows
private theorem box6980_15_gram57_run24_eq : (box6980_15_gram57_run16.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b451)) = box6980_15_gram57_run24 := by decide +kernel

private def box6980_15_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram57_run24.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286))).map Grid.toRows)
private def box6980_15_gram57_run32 : Option (Grid 12) := box6980_15_gram57_run32Rows.map Grid.ofRows
private theorem box6980_15_gram57_run32_eq : (box6980_15_gram57_run24.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286)) = box6980_15_gram57_run32 := by decide +kernel

private def box6980_15_gram57_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram57_run32.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243))).map Grid.toRows)
private def box6980_15_gram57_run40 : Option (Grid 12) := box6980_15_gram57_run40Rows.map Grid.ofRows
private theorem box6980_15_gram57_run40_eq : (box6980_15_gram57_run32.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243)) = box6980_15_gram57_run40 := by decide +kernel

private def box6980_15_gram57_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram57_run40.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462))).map Grid.toRows)
private def box6980_15_gram57_run48 : Option (Grid 12) := box6980_15_gram57_run48Rows.map Grid.ofRows
private theorem box6980_15_gram57_run48_eq : (box6980_15_gram57_run40.bind (run row6980Orientation.signs 8 0xb561b5212170b194b543b2439143b462)) = box6980_15_gram57_run48 := by decide +kernel

private theorem box6980_15_gram57_run : box6980_15_gram55_right.bind (run row6980Orientation.signs 56 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753765374538153715361536052b4325031) = box6980_15_gram57_run48 :=
  run_from_eq row6980Orientation.signs 8 48 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753765374538153715361536052b4325031 box6980_15_gram57_run0_eq (run_from_eq row6980Orientation.signs 8 40 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753 box6980_15_gram57_run8_eq (run_from_eq row6980Orientation.signs 8 32 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b45164517251325184317431652182702170 box6980_15_gram57_run16_eq (run_from_eq row6980Orientation.signs 8 24 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b451 box6980_15_gram57_run24_eq (run_from_eq row6980Orientation.signs 8 16 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286 box6980_15_gram57_run32_eq (run_from_eq row6980Orientation.signs 8 8 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243 box6980_15_gram57_run40_eq (box6980_15_gram57_run48_eq))))))

def box6980_15_gram57 : Tree 12 := .close 56 0xb561b5212170b194b543b2439143b462b162423064bab476b3657653b543b243a651725142513251652121704230b286b476b465b365a1747483b562a571b4516451725132518431743165218270217064305410b786b1a4a174748370638753765374538153715361536052b4325031
private theorem box6980_15_gram57_checked : box6980_15_gram57.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram55_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram57_run (by decide +kernel)

def box6980_15_gram55 : Tree 12 := .split 7 0x6430423054104251843154314031 3 5 (-83574794801487) box6980_15_gram56 box6980_15_gram57
private theorem box6980_15_gram55_checked : box6980_15_gram55.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram54_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram55_run box6980_15_gram55_left_eq box6980_15_gram55_right_eq box6980_15_gram56_checked box6980_15_gram57_checked

private def box6980_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram54_right.bind (run row6980Orientation.signs 8 0x654164b99685b465b46164519541543154214230))).map Grid.toRows)
private def box6980_15_gram58_run0 : Option (Grid 12) := box6980_15_gram58_run0Rows.map Grid.ofRows
private theorem box6980_15_gram58_run0_eq : (box6980_15_gram54_right.bind (run row6980Orientation.signs 8 0x654164b99685b465b46164519541543154214230)) = box6980_15_gram58_run0 := by decide +kernel

private def box6980_15_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram58_run0.bind (run row6980Orientation.signs 2 0x654164b9))).map Grid.toRows)
private def box6980_15_gram58_run8 : Option (Grid 12) := box6980_15_gram58_run8Rows.map Grid.ofRows
private theorem box6980_15_gram58_run8_eq : (box6980_15_gram58_run0.bind (run row6980Orientation.signs 2 0x654164b9)) = box6980_15_gram58_run8 := by decide +kernel

private theorem box6980_15_gram58_run : box6980_15_gram54_right.bind (run row6980Orientation.signs 10 0x654164b99685b465b46164519541543154214230) = box6980_15_gram58_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x654164b99685b465b46164519541543154214230 box6980_15_gram58_run0_eq (box6980_15_gram58_run8_eq)

def box6980_15_gram58 : Tree 12 := .close 10 0x654164b99685b465b46164519541543154214230
private theorem box6980_15_gram58_checked : box6980_15_gram58.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram54_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram58_run (by decide +kernel)

def box6980_15_gram54 : Tree 12 := .split 18 0x2170b37676535072b562725132516521217072517063765371536153b162b15250316521 3 4 (40402294723171) box6980_15_gram55 box6980_15_gram58
private theorem box6980_15_gram54_checked : box6980_15_gram54.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram54_run box6980_15_gram54_left_eq box6980_15_gram54_right_eq box6980_15_gram55_checked box6980_15_gram58_checked

def box6980_15_gram48 : Tree 12 := .split 16 0x91439381b586b286867376539143652182702170706387537653815371536153 1 5 (-21839760625736) box6980_15_gram49 box6980_15_gram54
private theorem box6980_15_gram48_checked : box6980_15_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram48_run box6980_15_gram48_left_eq box6980_15_gram48_right_eq box6980_15_gram49_checked box6980_15_gram54_checked

def box6980_15_gram38 : Tree 12 := .split 1 0x4031 3 5 (-89042814089373) box6980_15_gram39 box6980_15_gram48
private theorem box6980_15_gram38_checked : box6980_15_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram38_run box6980_15_gram38_left_eq box6980_15_gram38_right_eq box6980_15_gram39_checked box6980_15_gram48_checked

private def box6980_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram37_right.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a17474536451543154835473904384314031))).map Grid.toRows)
private def box6980_15_gram59_run0 : Option (Grid 12) := box6980_15_gram59_run0Rows.map Grid.ofRows
private theorem box6980_15_gram59_run0_eq : (box6980_15_gram37_right.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a17474536451543154835473904384314031)) = box6980_15_gram59_run0 := by decide +kernel

private def box6980_15_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram59_run0.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a174))).map Grid.toRows)
private def box6980_15_gram59_run8 : Option (Grid 12) := box6980_15_gram59_run8Rows.map Grid.ofRows
private theorem box6980_15_gram59_run8_eq : (box6980_15_gram59_run0.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a174)) = box6980_15_gram59_run8 := by decide +kernel

private def box6980_15_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram59_run8.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b9978596859385928595439072978593859285954354989385))).map Grid.toRows)
private def box6980_15_gram59_run16 : Option (Grid 12) := box6980_15_gram59_run16Rows.map Grid.ofRows
private theorem box6980_15_gram59_run16_eq : (box6980_15_gram59_run8.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b9978596859385928595439072978593859285954354989385)) = box6980_15_gram59_run16 := by decide +kernel

private def box6980_15_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram59_run16.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b99785968593859285))).map Grid.toRows)
private def box6980_15_gram59_run24 : Option (Grid 12) := box6980_15_gram59_run24Rows.map Grid.ofRows
private theorem box6980_15_gram59_run24_eq : (box6980_15_gram59_run16.bind (run row6980Orientation.signs 8 0x54835461849064b9b47696859673954390439072974064b99785968593859285)) = box6980_15_gram59_run24 := by decide +kernel

private def box6980_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram59_run24.bind (run row6980Orientation.signs 8 0x54835461849064b9b476968596739543))).map Grid.toRows)
private def box6980_15_gram59_run32 : Option (Grid 12) := box6980_15_gram59_run32Rows.map Grid.ofRows
private theorem box6980_15_gram59_run32_eq : (box6980_15_gram59_run24.bind (run row6980Orientation.signs 8 0x54835461849064b9b476968596739543)) = box6980_15_gram59_run32 := by decide +kernel

private theorem box6980_15_gram59_run : box6980_15_gram37_right.bind (run row6980Orientation.signs 40 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a17474536451543154835473904384314031) = box6980_15_gram59_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a17474536451543154835473904384314031 box6980_15_gram59_run0_eq (run_from_eq row6980Orientation.signs 8 24 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a174 box6980_15_gram59_run8_eq (run_from_eq row6980Orientation.signs 8 16 0x54835461849064b9b47696859673954390439072974064b9978596859385928595439072978593859285954354989385 box6980_15_gram59_run16_eq (run_from_eq row6980Orientation.signs 8 8 0x54835461849064b9b47696859673954390439072974064b99785968593859285 box6980_15_gram59_run24_eq (box6980_15_gram59_run32_eq))))

def box6980_15_gram59 : Tree 12 := .close 40 0x54835461849064b9b47696859673954390439072974064b997859685938592859543907297859385928595435498938595439385956464baa651b470a574a17474536451543154835473904384314031
private theorem box6980_15_gram59_checked : box6980_15_gram59.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram59_run (by decide +kernel)

def box6980_15_gram37 : Tree 12 := .split 20 0x7251652182702170b06272512170b286968572516521827021707251217086737063815376517251 3 4 (50928217492741) box6980_15_gram38 box6980_15_gram59
theorem box6980_15_gram37_checked : box6980_15_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram37_run box6980_15_gram37_left_eq box6980_15_gram37_right_eq box6980_15_gram38_checked box6980_15_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
