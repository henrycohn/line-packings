module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box08.Bounds

/-! # Gram checks for row 6980 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram13_left.bind (run row6980Orientation.signs 2 0x64314031))).map Grid.toRows)
private def box6980_8_gram14_run0 : Option (Grid 12) := box6980_8_gram14_run0Rows.map Grid.ofRows
private theorem box6980_8_gram14_run0_eq : (box6980_8_gram13_left.bind (run row6980Orientation.signs 2 0x64314031)) = box6980_8_gram14_run0 := by decide +kernel

private theorem box6980_8_gram14_run : box6980_8_gram13_left.bind (run row6980Orientation.signs 2 0x64314031) = box6980_8_gram14_run0 :=
  box6980_8_gram14_run0_eq

private def box6980_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram14_run0 0 0 1 5 (-7853170368207) false).map Grid.toRows)
private def box6980_8_gram14_left : Option (Grid 12) := box6980_8_gram14_leftRows.map Grid.ofRows
private theorem box6980_8_gram14_left_eq : splitChild? row6980Orientation.signs box6980_8_gram14_run0 0 0 1 5 (-7853170368207) false = box6980_8_gram14_left := by decide +kernel

private def box6980_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram14_run0 0 0 1 5 (-7853170368207) true).map Grid.toRows)
private def box6980_8_gram14_right : Option (Grid 12) := box6980_8_gram14_rightRows.map Grid.ofRows
private theorem box6980_8_gram14_right_eq : splitChild? row6980Orientation.signs box6980_8_gram14_run0 0 0 1 5 (-7853170368207) true = box6980_8_gram14_right := by decide +kernel

private def box6980_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram14_left.bind (run row6980Orientation.signs 2 0x42105361))).map Grid.toRows)
private def box6980_8_gram15_run0 : Option (Grid 12) := box6980_8_gram15_run0Rows.map Grid.ofRows
private theorem box6980_8_gram15_run0_eq : (box6980_8_gram14_left.bind (run row6980Orientation.signs 2 0x42105361)) = box6980_8_gram15_run0 := by decide +kernel

private theorem box6980_8_gram15_run : box6980_8_gram14_left.bind (run row6980Orientation.signs 2 0x42105361) = box6980_8_gram15_run0 :=
  box6980_8_gram15_run0_eq

private def box6980_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram15_run0 0 0 3 5 (-103475980637136) false).map Grid.toRows)
private def box6980_8_gram15_left : Option (Grid 12) := box6980_8_gram15_leftRows.map Grid.ofRows
private theorem box6980_8_gram15_left_eq : splitChild? row6980Orientation.signs box6980_8_gram15_run0 0 0 3 5 (-103475980637136) false = box6980_8_gram15_left := by decide +kernel

private def box6980_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram15_run0 0 0 3 5 (-103475980637136) true).map Grid.toRows)
private def box6980_8_gram15_right : Option (Grid 12) := box6980_8_gram15_rightRows.map Grid.ofRows
private theorem box6980_8_gram15_right_eq : splitChild? row6980Orientation.signs box6980_8_gram15_run0 0 0 3 5 (-103475980637136) true = box6980_8_gram15_right := by decide +kernel

private def box6980_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram15_left.bind (run row6980Orientation.signs 8 0x65816185816586738753765361535386518665838673536176516531516387536153))).map Grid.toRows)
private def box6980_8_gram16_run0 : Option (Grid 12) := box6980_8_gram16_run0Rows.map Grid.ofRows
private theorem box6980_8_gram16_run0_eq : (box6980_8_gram15_left.bind (run row6980Orientation.signs 8 0x65816185816586738753765361535386518665838673536176516531516387536153)) = box6980_8_gram16_run0 := by decide +kernel

private def box6980_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram16_run0.bind (run row6980Orientation.signs 8 0x658161858165867387537653615353865186))).map Grid.toRows)
private def box6980_8_gram16_run8 : Option (Grid 12) := box6980_8_gram16_run8Rows.map Grid.ofRows
private theorem box6980_8_gram16_run8_eq : (box6980_8_gram16_run0.bind (run row6980Orientation.signs 8 0x658161858165867387537653615353865186)) = box6980_8_gram16_run8 := by decide +kernel

private def box6980_8_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram16_run8.bind (run row6980Orientation.signs 1 0x6581))).map Grid.toRows)
private def box6980_8_gram16_run16 : Option (Grid 12) := box6980_8_gram16_run16Rows.map Grid.ofRows
private theorem box6980_8_gram16_run16_eq : (box6980_8_gram16_run8.bind (run row6980Orientation.signs 1 0x6581)) = box6980_8_gram16_run16 := by decide +kernel

private theorem box6980_8_gram16_run : box6980_8_gram15_left.bind (run row6980Orientation.signs 17 0x65816185816586738753765361535386518665838673536176516531516387536153) = box6980_8_gram16_run16 :=
  run_from_eq row6980Orientation.signs 8 9 0x65816185816586738753765361535386518665838673536176516531516387536153 box6980_8_gram16_run0_eq (run_from_eq row6980Orientation.signs 8 1 0x658161858165867387537653615353865186 box6980_8_gram16_run8_eq (box6980_8_gram16_run16_eq))

def box6980_8_gram16 : Tree 12 := .close 17 0x65816185816586738753765361535386518665838673536176516531516387536153
private theorem box6980_8_gram16_checked : box6980_8_gram16.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram16_run (by decide +kernel)

private def box6980_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram15_right.bind (run row6980Orientation.signs 8 0xb062b2868270217050727251217072514270217074838673706376518431875381536153))).map Grid.toRows)
private def box6980_8_gram17_run0 : Option (Grid 12) := box6980_8_gram17_run0Rows.map Grid.ofRows
private theorem box6980_8_gram17_run0_eq : (box6980_8_gram15_right.bind (run row6980Orientation.signs 8 0xb062b2868270217050727251217072514270217074838673706376518431875381536153)) = box6980_8_gram17_run0 := by decide +kernel

private def box6980_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram17_run0.bind (run row6980Orientation.signs 8 0xb062b28682702170507272512170725142702170))).map Grid.toRows)
private def box6980_8_gram17_run8 : Option (Grid 12) := box6980_8_gram17_run8Rows.map Grid.ofRows
private theorem box6980_8_gram17_run8_eq : (box6980_8_gram17_run0.bind (run row6980Orientation.signs 8 0xb062b28682702170507272512170725142702170)) = box6980_8_gram17_run8 := by decide +kernel

private def box6980_8_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram17_run8.bind (run row6980Orientation.signs 2 0xb062b286))).map Grid.toRows)
private def box6980_8_gram17_run16 : Option (Grid 12) := box6980_8_gram17_run16Rows.map Grid.ofRows
private theorem box6980_8_gram17_run16_eq : (box6980_8_gram17_run8.bind (run row6980Orientation.signs 2 0xb062b286)) = box6980_8_gram17_run16 := by decide +kernel

private theorem box6980_8_gram17_run : box6980_8_gram15_right.bind (run row6980Orientation.signs 18 0xb062b2868270217050727251217072514270217074838673706376518431875381536153) = box6980_8_gram17_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0xb062b2868270217050727251217072514270217074838673706376518431875381536153 box6980_8_gram17_run0_eq (run_from_eq row6980Orientation.signs 8 2 0xb062b28682702170507272512170725142702170 box6980_8_gram17_run8_eq (box6980_8_gram17_run16_eq))

private def box6980_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram17_run16 0 0 3 4 (45045204046023) false).map Grid.toRows)
private def box6980_8_gram17_left : Option (Grid 12) := box6980_8_gram17_leftRows.map Grid.ofRows
private theorem box6980_8_gram17_left_eq : splitChild? row6980Orientation.signs box6980_8_gram17_run16 0 0 3 4 (45045204046023) false = box6980_8_gram17_left := by decide +kernel

private def box6980_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram17_run16 0 0 3 4 (45045204046023) true).map Grid.toRows)
private def box6980_8_gram17_right : Option (Grid 12) := box6980_8_gram17_rightRows.map Grid.ofRows
private theorem box6980_8_gram17_right_eq : splitChild? row6980Orientation.signs box6980_8_gram17_run16 0 0 3 4 (45045204046023) true = box6980_8_gram17_right := by decide +kernel

private def box6980_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram17_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_8_gram18_run0 : Option (Grid 12) := box6980_8_gram18_run0Rows.map Grid.ofRows
private theorem box6980_8_gram18_run0_eq : (box6980_8_gram17_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_8_gram18_run0 := by decide +kernel

private theorem box6980_8_gram18_run : box6980_8_gram17_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_8_gram18_run0 :=
  box6980_8_gram18_run0_eq

private def box6980_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram18_run0 0 0 1 5 (-22229558519181) false).map Grid.toRows)
private def box6980_8_gram18_left : Option (Grid 12) := box6980_8_gram18_leftRows.map Grid.ofRows
private theorem box6980_8_gram18_left_eq : splitChild? row6980Orientation.signs box6980_8_gram18_run0 0 0 1 5 (-22229558519181) false = box6980_8_gram18_left := by decide +kernel

private def box6980_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram18_run0 0 0 1 5 (-22229558519181) true).map Grid.toRows)
private def box6980_8_gram18_right : Option (Grid 12) := box6980_8_gram18_rightRows.map Grid.ofRows
private theorem box6980_8_gram18_right_eq : splitChild? row6980Orientation.signs box6980_8_gram18_run0 0 0 1 5 (-22229558519181) true = box6980_8_gram18_right := by decide +kernel

private theorem box6980_8_gram19_run : box6980_8_gram18_left.bind (run row6980Orientation.signs 0 0x0) = box6980_8_gram18_left :=
  run_from_zero row6980Orientation.signs 0 box6980_8_gram18_left

private def box6980_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram18_left 0 0 3 5 (-90643747783371) false).map Grid.toRows)
private def box6980_8_gram19_left : Option (Grid 12) := box6980_8_gram19_leftRows.map Grid.ofRows
private theorem box6980_8_gram19_left_eq : splitChild? row6980Orientation.signs box6980_8_gram18_left 0 0 3 5 (-90643747783371) false = box6980_8_gram19_left := by decide +kernel

private def box6980_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram18_left 0 0 3 5 (-90643747783371) true).map Grid.toRows)
private def box6980_8_gram19_right : Option (Grid 12) := box6980_8_gram19_rightRows.map Grid.ofRows
private theorem box6980_8_gram19_right_eq : splitChild? row6980Orientation.signs box6980_8_gram18_left 0 0 3 5 (-90643747783371) true = box6980_8_gram19_right := by decide +kernel

private def box6980_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram19_left.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a57172518431743121708175a174718351837063875376538153))).map Grid.toRows)
private def box6980_8_gram20_run0 : Option (Grid 12) := box6980_8_gram20_run0Rows.map Grid.ofRows
private theorem box6980_8_gram20_run0_eq : (box6980_8_gram19_left.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a57172518431743121708175a174718351837063875376538153)) = box6980_8_gram20_run0 := by decide +kernel

private def box6980_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram20_run0.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a5717251843174312170))).map Grid.toRows)
private def box6980_8_gram20_run8 : Option (Grid 12) := box6980_8_gram20_run8Rows.map Grid.ofRows
private theorem box6980_8_gram20_run8_eq : (box6980_8_gram20_run0.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a5717251843174312170)) = box6980_8_gram20_run8 := by decide +kernel

private def box6980_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram20_run8.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174))).map Grid.toRows)
private def box6980_8_gram20_run16 : Option (Grid 12) := box6980_8_gram20_run16Rows.map Grid.ofRows
private theorem box6980_8_gram20_run16_eq : (box6980_8_gram20_run8.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174)) = box6980_8_gram20_run16 := by decide +kernel

private def box6980_8_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram20_run16.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b2868673))).map Grid.toRows)
private def box6980_8_gram20_run24 : Option (Grid 12) := box6980_8_gram20_run24Rows.map Grid.ofRows
private theorem box6980_8_gram20_run24_eq : (box6980_8_gram20_run16.bind (run row6980Orientation.signs 8 0x71a4a1727421217042a7a2b6b2868673)) = box6980_8_gram20_run24 := by decide +kernel

private theorem box6980_8_gram20_run : box6980_8_gram19_left.bind (run row6980Orientation.signs 32 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a57172518431743121708175a174718351837063875376538153) = box6980_8_gram20_run24 :=
  run_from_eq row6980Orientation.signs 8 24 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a57172518431743121708175a174718351837063875376538153 box6980_8_gram20_run0_eq (run_from_eq row6980Orientation.signs 8 16 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a5717251843174312170 box6980_8_gram20_run8_eq (run_from_eq row6980Orientation.signs 8 8 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174 box6980_8_gram20_run16_eq (box6980_8_gram20_run24_eq)))

def box6980_8_gram20 : Tree 12 := .close 32 0x71a4a1727421217042a7a2b6b28686737063a65176517251652182702170a174748371836153a57172518431743121708175a174718351837063875376538153
private theorem box6980_8_gram20_checked : box6980_8_gram20.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram20_run (by decide +kernel)

private def box6980_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram19_right.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a174748371835183867370638753765381537153615360525031))).map Grid.toRows)
private def box6980_8_gram21_run0 : Option (Grid 12) := box6980_8_gram21_run0Rows.map Grid.ofRows
private theorem box6980_8_gram21_run0_eq : (box6980_8_gram19_right.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a174748371835183867370638753765381537153615360525031)) = box6980_8_gram21_run0 := by decide +kernel

private def box6980_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram21_run0.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a1747483718351838673))).map Grid.toRows)
private def box6980_8_gram21_run8 : Option (Grid 12) := box6980_8_gram21_run8Rows.map Grid.ofRows
private theorem box6980_8_gram21_run8_eq : (box6980_8_gram21_run0.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a1747483718351838673)) = box6980_8_gram21_run8 := by decide +kernel

private def box6980_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram21_run8.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251))).map Grid.toRows)
private def box6980_8_gram21_run16 : Option (Grid 12) := box6980_8_gram21_run16Rows.map Grid.ofRows
private theorem box6980_8_gram21_run16_eq : (box6980_8_gram21_run8.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251)) = box6980_8_gram21_run16 := by decide +kernel

private def box6980_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram21_run16.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a1747653))).map Grid.toRows)
private def box6980_8_gram21_run24 : Option (Grid 12) := box6980_8_gram21_run24Rows.map Grid.ofRows
private theorem box6980_8_gram21_run24_eq : (box6980_8_gram21_run16.bind (run row6980Orientation.signs 8 0xa57172513251a2703210b286b3768265a1747653)) = box6980_8_gram21_run24 := by decide +kernel

private def box6980_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram21_run24.bind (run row6980Orientation.signs 2 0xa5717251))).map Grid.toRows)
private def box6980_8_gram21_run32 : Option (Grid 12) := box6980_8_gram21_run32Rows.map Grid.ofRows
private theorem box6980_8_gram21_run32_eq : (box6980_8_gram21_run24.bind (run row6980Orientation.signs 2 0xa5717251)) = box6980_8_gram21_run32 := by decide +kernel

private theorem box6980_8_gram21_run : box6980_8_gram19_right.bind (run row6980Orientation.signs 34 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a174748371835183867370638753765381537153615360525031) = box6980_8_gram21_run32 :=
  run_from_eq row6980Orientation.signs 8 26 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a174748371835183867370638753765381537153615360525031 box6980_8_gram21_run0_eq (run_from_eq row6980Orientation.signs 8 18 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a1747483718351838673 box6980_8_gram21_run8_eq (run_from_eq row6980Orientation.signs 8 10 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251 box6980_8_gram21_run16_eq (run_from_eq row6980Orientation.signs 8 2 0xa57172513251a2703210b286b3768265a1747653 box6980_8_gram21_run24_eq (box6980_8_gram21_run32_eq))))

private def box6980_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram21_run32 0 0 3 4 (33638119222057) false).map Grid.toRows)
private def box6980_8_gram21_left : Option (Grid 12) := box6980_8_gram21_leftRows.map Grid.ofRows
private theorem box6980_8_gram21_left_eq : splitChild? row6980Orientation.signs box6980_8_gram21_run32 0 0 3 4 (33638119222057) false = box6980_8_gram21_left := by decide +kernel

private def box6980_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram21_run32 0 0 3 4 (33638119222057) true).map Grid.toRows)
private def box6980_8_gram21_right : Option (Grid 12) := box6980_8_gram21_rightRows.map Grid.ofRows
private theorem box6980_8_gram21_right_eq : splitChild? row6980Orientation.signs box6980_8_gram21_run32 0 0 3 4 (33638119222057) true = box6980_8_gram21_right := by decide +kernel

private def box6980_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram21_left.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a651423042a7a2b6a1747483a651843174314031))).map Grid.toRows)
private def box6980_8_gram22_run0 : Option (Grid 12) := box6980_8_gram22_run0Rows.map Grid.ofRows
private theorem box6980_8_gram22_run0_eq : (box6980_8_gram21_left.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a651423042a7a2b6a1747483a651843174314031)) = box6980_8_gram22_run0 := by decide +kernel

private def box6980_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram22_run0.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a6514230))).map Grid.toRows)
private def box6980_8_gram22_run8 : Option (Grid 12) := box6980_8_gram22_run8Rows.map Grid.ofRows
private theorem box6980_8_gram22_run8_eq : (box6980_8_gram22_run0.bind (run row6980Orientation.signs 8 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a6514230)) = box6980_8_gram22_run8 := by decide +kernel

private def box6980_8_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram22_run8.bind (run row6980Orientation.signs 7 0x71a47463a17264baa2b6b432a651))).map Grid.toRows)
private def box6980_8_gram22_run16 : Option (Grid 12) := box6980_8_gram22_run16Rows.map Grid.ofRows
private theorem box6980_8_gram22_run16_eq : (box6980_8_gram22_run8.bind (run row6980Orientation.signs 7 0x71a47463a17264baa2b6b432a651)) = box6980_8_gram22_run16 := by decide +kernel

private theorem box6980_8_gram22_run : box6980_8_gram21_left.bind (run row6980Orientation.signs 23 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a651423042a7a2b6a1747483a651843174314031) = box6980_8_gram22_run16 :=
  run_from_eq row6980Orientation.signs 8 15 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a651423042a7a2b6a1747483a651843174314031 box6980_8_gram22_run0_eq (run_from_eq row6980Orientation.signs 8 7 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a6514230 box6980_8_gram22_run8_eq (box6980_8_gram22_run16_eq))

def box6980_8_gram22 : Tree 12 := .close 23 0x71a47463a17264baa2b6b432a65142a7a2b6a17474a2a571a271a651423042a7a2b6a1747483a651843174314031
private theorem box6980_8_gram22_checked : box6980_8_gram22.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram22_run (by decide +kernel)

private def box6980_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram21_right.bind (run row6980Orientation.signs 8 0x5432324042989285954184315431403154214230))).map Grid.toRows)
private def box6980_8_gram23_run0 : Option (Grid 12) := box6980_8_gram23_run0Rows.map Grid.ofRows
private theorem box6980_8_gram23_run0_eq : (box6980_8_gram21_right.bind (run row6980Orientation.signs 8 0x5432324042989285954184315431403154214230)) = box6980_8_gram23_run0 := by decide +kernel

private def box6980_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram23_run0.bind (run row6980Orientation.signs 2 0x54323240))).map Grid.toRows)
private def box6980_8_gram23_run8 : Option (Grid 12) := box6980_8_gram23_run8Rows.map Grid.ofRows
private theorem box6980_8_gram23_run8_eq : (box6980_8_gram23_run0.bind (run row6980Orientation.signs 2 0x54323240)) = box6980_8_gram23_run8 := by decide +kernel

private theorem box6980_8_gram23_run : box6980_8_gram21_right.bind (run row6980Orientation.signs 10 0x5432324042989285954184315431403154214230) = box6980_8_gram23_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x5432324042989285954184315431403154214230 box6980_8_gram23_run0_eq (box6980_8_gram23_run8_eq)

def box6980_8_gram23 : Tree 12 := .close 10 0x5432324042989285954184315431403154214230
private theorem box6980_8_gram23_checked : box6980_8_gram23.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram23_run (by decide +kernel)

def box6980_8_gram21 : Tree 12 := .split 34 0xa57172513251a2703210b286b3768265a17476539143a071652174218270217042307251325174312170a174748371835183867370638753765381537153615360525031 3 4 (33638119222057) box6980_8_gram22 box6980_8_gram23
private theorem box6980_8_gram21_checked : box6980_8_gram21.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram21_run box6980_8_gram21_left_eq box6980_8_gram21_right_eq box6980_8_gram22_checked box6980_8_gram23_checked

def box6980_8_gram19 : Tree 12 := .split 0 0x0 3 5 (-90643747783371) box6980_8_gram20 box6980_8_gram21
private theorem box6980_8_gram19_checked : box6980_8_gram19.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram19_run box6980_8_gram19_left_eq box6980_8_gram19_right_eq box6980_8_gram20_checked box6980_8_gram21_checked

private def box6980_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram18_right.bind (run row6980Orientation.signs 8 0x7251542121704230a5713261a17492867063615376517251))).map Grid.toRows)
private def box6980_8_gram24_run0 : Option (Grid 12) := box6980_8_gram24_run0Rows.map Grid.ofRows
private theorem box6980_8_gram24_run0_eq : (box6980_8_gram18_right.bind (run row6980Orientation.signs 8 0x7251542121704230a5713261a17492867063615376517251)) = box6980_8_gram24_run0 := by decide +kernel

private def box6980_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram24_run0.bind (run row6980Orientation.signs 4 0x7251542121704230))).map Grid.toRows)
private def box6980_8_gram24_run8 : Option (Grid 12) := box6980_8_gram24_run8Rows.map Grid.ofRows
private theorem box6980_8_gram24_run8_eq : (box6980_8_gram24_run0.bind (run row6980Orientation.signs 4 0x7251542121704230)) = box6980_8_gram24_run8 := by decide +kernel

private theorem box6980_8_gram24_run : box6980_8_gram18_right.bind (run row6980Orientation.signs 12 0x7251542121704230a5713261a17492867063615376517251) = box6980_8_gram24_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x7251542121704230a5713261a17492867063615376517251 box6980_8_gram24_run0_eq (box6980_8_gram24_run8_eq)

private def box6980_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram24_run8 0 0 3 5 (-90643747783371) false).map Grid.toRows)
private def box6980_8_gram24_left : Option (Grid 12) := box6980_8_gram24_leftRows.map Grid.ofRows
private theorem box6980_8_gram24_left_eq : splitChild? row6980Orientation.signs box6980_8_gram24_run8 0 0 3 5 (-90643747783371) false = box6980_8_gram24_left := by decide +kernel

private def box6980_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram24_run8 0 0 3 5 (-90643747783371) true).map Grid.toRows)
private def box6980_8_gram24_right : Option (Grid 12) := box6980_8_gram24_rightRows.map Grid.ofRows
private theorem box6980_8_gram24_right_eq : splitChild? row6980Orientation.signs box6980_8_gram24_run8 0 0 3 5 (-90643747783371) true = box6980_8_gram24_right := by decide +kernel

private def box6980_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram24_left.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a17474837183867370638753765374538153615354315031))).map Grid.toRows)
private def box6980_8_gram25_run0 : Option (Grid 12) := box6980_8_gram25_run0Rows.map Grid.ofRows
private theorem box6980_8_gram25_run0_eq : (box6980_8_gram24_left.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a17474837183867370638753765374538153615354315031)) = box6980_8_gram25_run0 := by decide +kernel

private def box6980_8_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run0.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a174748371838673))).map Grid.toRows)
private def box6980_8_gram25_run8 : Option (Grid 12) := box6980_8_gram25_run8Rows.map Grid.ofRows
private theorem box6980_8_gram25_run8_eq : (box6980_8_gram25_run0.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a174748371838673)) = box6980_8_gram25_run8 := by decide +kernel

private def box6980_8_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run8.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031))).map Grid.toRows)
private def box6980_8_gram25_run16 : Option (Grid 12) := box6980_8_gram25_run16Rows.map Grid.ofRows
private theorem box6980_8_gram25_run16_eq : (box6980_8_gram25_run8.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031)) = box6980_8_gram25_run16 := by decide +kernel

private def box6980_8_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run16.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571))).map Grid.toRows)
private def box6980_8_gram25_run24 : Option (Grid 12) := box6980_8_gram25_run24Rows.map Grid.ofRows
private theorem box6980_8_gram25_run24_eq : (box6980_8_gram25_run16.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571)) = box6980_8_gram25_run24 := by decide +kernel

private def box6980_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run24.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4))).map Grid.toRows)
private def box6980_8_gram25_run32 : Option (Grid 12) := box6980_8_gram25_run32Rows.map Grid.ofRows
private theorem box6980_8_gram25_run32_eq : (box6980_8_gram25_run24.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4)) = box6980_8_gram25_run32 := by decide +kernel

private def box6980_8_gram25_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run32.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a65176517251))).map Grid.toRows)
private def box6980_8_gram25_run40 : Option (Grid 12) := box6980_8_gram25_run40Rows.map Grid.ofRows
private theorem box6980_8_gram25_run40_eq : (box6980_8_gram25_run32.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a65176517251)) = box6980_8_gram25_run40 := by decide +kernel

private def box6980_8_gram25_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run40.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176))).map Grid.toRows)
private def box6980_8_gram25_run48 : Option (Grid 12) := box6980_8_gram25_run48Rows.map Grid.ofRows
private theorem box6980_8_gram25_run48_eq : (box6980_8_gram25_run40.bind (run row6980Orientation.signs 8 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176)) = box6980_8_gram25_run48 := by decide +kernel

private def box6980_8_gram25_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram25_run48.bind (run row6980Orientation.signs 5 0xa17474a2a172a2714271))).map Grid.toRows)
private def box6980_8_gram25_run56 : Option (Grid 12) := box6980_8_gram25_run56Rows.map Grid.ofRows
private theorem box6980_8_gram25_run56_eq : (box6980_8_gram25_run48.bind (run row6980Orientation.signs 5 0xa17474a2a172a2714271)) = box6980_8_gram25_run56 := by decide +kernel

private theorem box6980_8_gram25_run : box6980_8_gram24_left.bind (run row6980Orientation.signs 61 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a17474837183867370638753765374538153615354315031) = box6980_8_gram25_run56 :=
  run_from_eq row6980Orientation.signs 8 53 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a17474837183867370638753765374538153615354315031 box6980_8_gram25_run0_eq (run_from_eq row6980Orientation.signs 8 45 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a174748371838673 box6980_8_gram25_run8_eq (run_from_eq row6980Orientation.signs 8 37 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031 box6980_8_gram25_run16_eq (run_from_eq row6980Orientation.signs 8 29 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571 box6980_8_gram25_run24_eq (run_from_eq row6980Orientation.signs 8 21 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4 box6980_8_gram25_run32_eq (run_from_eq row6980Orientation.signs 8 13 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a65176517251 box6980_8_gram25_run40_eq (run_from_eq row6980Orientation.signs 8 5 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176 box6980_8_gram25_run48_eq (box6980_8_gram25_run56_eq)))))))

def box6980_8_gram25 : Tree 12 := .close 61 0xa17474a2a172a2714271a241742174a0217042a7a2b6a086a176b265b562b5a1a571a071a651765172516521a870a2702170a176a875b165b1a4a1747483867371637063b562b152a571a071a65176517251a051843174318031603165212170b586a17474837183867370638753765374538153615354315031
private theorem box6980_8_gram25_checked : box6980_8_gram25.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram25_run (by decide +kernel)

private def box6980_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram24_right.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b586718386737063875376538153615360525031))).map Grid.toRows)
private def box6980_8_gram26_run0 : Option (Grid 12) := box6980_8_gram26_run0Rows.map Grid.ofRows
private theorem box6980_8_gram26_run0_eq : (box6980_8_gram24_right.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b586718386737063875376538153615360525031)) = box6980_8_gram26_run0 := by decide +kernel

private def box6980_8_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram26_run0.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b5867183))).map Grid.toRows)
private def box6980_8_gram26_run8 : Option (Grid 12) := box6980_8_gram26_run8Rows.map Grid.ofRows
private theorem box6980_8_gram26_run8_eq : (box6980_8_gram26_run0.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b5867183)) = box6980_8_gram26_run8 := by decide +kernel

private def box6980_8_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram26_run8.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b37676539143938172513251652121708265b165))).map Grid.toRows)
private def box6980_8_gram26_run16 : Option (Grid 12) := box6980_8_gram26_run16Rows.map Grid.ofRows
private theorem box6980_8_gram26_run16_eq : (box6980_8_gram26_run8.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b37676539143938172513251652121708265b165)) = box6980_8_gram26_run16 := by decide +kernel

private def box6980_8_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram26_run16.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b3767653))).map Grid.toRows)
private def box6980_8_gram26_run24 : Option (Grid 12) := box6980_8_gram26_run24Rows.map Grid.ofRows
private theorem box6980_8_gram26_run24_eq : (box6980_8_gram26_run16.bind (run row6980Orientation.signs 8 0x927197859586b2869681938182703210b3767653)) = box6980_8_gram26_run24 := by decide +kernel

private def box6980_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram26_run24.bind (run row6980Orientation.signs 2 0x92719785))).map Grid.toRows)
private def box6980_8_gram26_run32 : Option (Grid 12) := box6980_8_gram26_run32Rows.map Grid.ofRows
private theorem box6980_8_gram26_run32_eq : (box6980_8_gram26_run24.bind (run row6980Orientation.signs 2 0x92719785)) = box6980_8_gram26_run32 := by decide +kernel

private theorem box6980_8_gram26_run : box6980_8_gram24_right.bind (run row6980Orientation.signs 34 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b586718386737063875376538153615360525031) = box6980_8_gram26_run32 :=
  run_from_eq row6980Orientation.signs 8 26 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b586718386737063875376538153615360525031 box6980_8_gram26_run0_eq (run_from_eq row6980Orientation.signs 8 18 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b5867183 box6980_8_gram26_run8_eq (run_from_eq row6980Orientation.signs 8 10 0x927197859586b2869681938182703210b37676539143938172513251652121708265b165 box6980_8_gram26_run16_eq (run_from_eq row6980Orientation.signs 8 2 0x927197859586b2869681938182703210b3767653 box6980_8_gram26_run24_eq (box6980_8_gram26_run32_eq))))

private def box6980_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram26_run32 0 0 3 4 (33638119222057) false).map Grid.toRows)
private def box6980_8_gram26_left : Option (Grid 12) := box6980_8_gram26_leftRows.map Grid.ofRows
private theorem box6980_8_gram26_left_eq : splitChild? row6980Orientation.signs box6980_8_gram26_run32 0 0 3 4 (33638119222057) false = box6980_8_gram26_left := by decide +kernel

private def box6980_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram26_run32 0 0 3 4 (33638119222057) true).map Grid.toRows)
private def box6980_8_gram26_right : Option (Grid 12) := box6980_8_gram26_rightRows.map Grid.ofRows
private theorem box6980_8_gram26_right_eq : splitChild? row6980Orientation.signs box6980_8_gram26_run32 0 0 3 4 (33638119222057) true = box6980_8_gram26_right := by decide +kernel

private def box6980_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram26_left.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230b1a4a174748342518431743154314031))).map Grid.toRows)
private def box6980_8_gram27_run0 : Option (Grid 12) := box6980_8_gram27_run0Rows.map Grid.ofRows
private theorem box6980_8_gram27_run0_eq : (box6980_8_gram26_left.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230b1a4a174748342518431743154314031)) = box6980_8_gram27_run0 := by decide +kernel

private def box6980_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram27_run0.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230))).map Grid.toRows)
private def box6980_8_gram27_run8 : Option (Grid 12) := box6980_8_gram27_run8Rows.map Grid.ofRows
private theorem box6980_8_gram27_run8_eq : (box6980_8_gram27_run0.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230)) = box6980_8_gram27_run8 := by decide +kernel

private def box6980_8_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram27_run8.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6))).map Grid.toRows)
private def box6980_8_gram27_run16 : Option (Grid 12) := box6980_8_gram27_run16Rows.map Grid.ofRows
private theorem box6980_8_gram27_run16_eq : (box6980_8_gram27_run8.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6)) = box6980_8_gram27_run16 := by decide +kernel

private def box6980_8_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram27_run16.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165))).map Grid.toRows)
private def box6980_8_gram27_run24 : Option (Grid 12) := box6980_8_gram27_run24Rows.map Grid.ofRows
private theorem box6980_8_gram27_run24_eq : (box6980_8_gram27_run16.bind (run row6980Orientation.signs 8 0x42a1a2714261a251a24164baa1b6b465b165)) = box6980_8_gram27_run24 := by decide +kernel

private def box6980_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram27_run24.bind (run row6980Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box6980_8_gram27_run32 : Option (Grid 12) := box6980_8_gram27_run32Rows.map Grid.ofRows
private theorem box6980_8_gram27_run32_eq : (box6980_8_gram27_run24.bind (run row6980Orientation.signs 1 0x42a1)) = box6980_8_gram27_run32 := by decide +kernel

private theorem box6980_8_gram27_run : box6980_8_gram26_left.bind (run row6980Orientation.signs 33 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230b1a4a174748342518431743154314031) = box6980_8_gram27_run32 :=
  run_from_eq row6980Orientation.signs 8 25 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230b1a4a174748342518431743154314031 box6980_8_gram27_run0_eq (run_from_eq row6980Orientation.signs 8 17 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230 box6980_8_gram27_run8_eq (run_from_eq row6980Orientation.signs 8 9 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6 box6980_8_gram27_run16_eq (run_from_eq row6980Orientation.signs 8 1 0x42a1a2714261a251a24164baa1b6b465b165 box6980_8_gram27_run24_eq (box6980_8_gram27_run32_eq))))

def box6980_8_gram27 : Tree 12 := .close 33 0x42a1a2714261a251a24164baa1b6b465b165b1a471a4a172b432b5a164ba42a7a2b6a176a651b432a571b461542164304230b1a4a174748342518431743154314031
private theorem box6980_8_gram27_checked : box6980_8_gram27.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram27_run (by decide +kernel)

private def box6980_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram26_right.bind (run row6980Orientation.signs 8 0x51b6b586b894b19491439172b45154315421978042989785b1a493849084954392439043543290418431423140314230))).map Grid.toRows)
private def box6980_8_gram28_run0 : Option (Grid 12) := box6980_8_gram28_run0Rows.map Grid.ofRows
private theorem box6980_8_gram28_run0_eq : (box6980_8_gram26_right.bind (run row6980Orientation.signs 8 0x51b6b586b894b19491439172b45154315421978042989785b1a493849084954392439043543290418431423140314230)) = box6980_8_gram28_run0 := by decide +kernel

private def box6980_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram28_run0.bind (run row6980Orientation.signs 8 0x51b6b586b894b19491439172b45154315421978042989785b1a4938490849543))).map Grid.toRows)
private def box6980_8_gram28_run8 : Option (Grid 12) := box6980_8_gram28_run8Rows.map Grid.ofRows
private theorem box6980_8_gram28_run8_eq : (box6980_8_gram28_run0.bind (run row6980Orientation.signs 8 0x51b6b586b894b19491439172b45154315421978042989785b1a4938490849543)) = box6980_8_gram28_run8 := by decide +kernel

private def box6980_8_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram28_run8.bind (run row6980Orientation.signs 8 0x51b6b586b894b19491439172b4515431))).map Grid.toRows)
private def box6980_8_gram28_run16 : Option (Grid 12) := box6980_8_gram28_run16Rows.map Grid.ofRows
private theorem box6980_8_gram28_run16_eq : (box6980_8_gram28_run8.bind (run row6980Orientation.signs 8 0x51b6b586b894b19491439172b4515431)) = box6980_8_gram28_run16 := by decide +kernel

private theorem box6980_8_gram28_run : box6980_8_gram26_right.bind (run row6980Orientation.signs 24 0x51b6b586b894b19491439172b45154315421978042989785b1a493849084954392439043543290418431423140314230) = box6980_8_gram28_run16 :=
  run_from_eq row6980Orientation.signs 8 16 0x51b6b586b894b19491439172b45154315421978042989785b1a493849084954392439043543290418431423140314230 box6980_8_gram28_run0_eq (run_from_eq row6980Orientation.signs 8 8 0x51b6b586b894b19491439172b45154315421978042989785b1a4938490849543 box6980_8_gram28_run8_eq (box6980_8_gram28_run16_eq))

def box6980_8_gram28 : Tree 12 := .close 24 0x51b6b586b894b19491439172b45154315421978042989785b1a493849084954392439043543290418431423140314230
private theorem box6980_8_gram28_checked : box6980_8_gram28.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram28_run (by decide +kernel)

def box6980_8_gram26 : Tree 12 := .split 34 0x927197859586b2869681938182703210b37676539143938172513251652121708265b1659143b562b152725165212170b586718386737063875376538153615360525031 3 4 (33638119222057) box6980_8_gram27 box6980_8_gram28
private theorem box6980_8_gram26_checked : box6980_8_gram26.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram26_run box6980_8_gram26_left_eq box6980_8_gram26_right_eq box6980_8_gram27_checked box6980_8_gram28_checked

def box6980_8_gram24 : Tree 12 := .split 12 0x7251542121704230a5713261a17492867063615376517251 3 5 (-90643747783371) box6980_8_gram25 box6980_8_gram26
private theorem box6980_8_gram24_checked : box6980_8_gram24.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram24_run box6980_8_gram24_left_eq box6980_8_gram24_right_eq box6980_8_gram25_checked box6980_8_gram26_checked

def box6980_8_gram18 : Tree 12 := .split 1 0x4031 1 5 (-22229558519181) box6980_8_gram19 box6980_8_gram24
private theorem box6980_8_gram18_checked : box6980_8_gram18.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram18_run box6980_8_gram18_left_eq box6980_8_gram18_right_eq box6980_8_gram19_checked box6980_8_gram24_checked

private def box6980_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram17_right.bind (run row6980Orientation.signs 6 0x914354869384843140316430))).map Grid.toRows)
private def box6980_8_gram29_run0 : Option (Grid 12) := box6980_8_gram29_run0Rows.map Grid.ofRows
private theorem box6980_8_gram29_run0_eq : (box6980_8_gram17_right.bind (run row6980Orientation.signs 6 0x914354869384843140316430)) = box6980_8_gram29_run0 := by decide +kernel

private theorem box6980_8_gram29_run : box6980_8_gram17_right.bind (run row6980Orientation.signs 6 0x914354869384843140316430) = box6980_8_gram29_run0 :=
  box6980_8_gram29_run0_eq

private def box6980_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram29_run0 0 0 1 5 (-22229558519181) false).map Grid.toRows)
private def box6980_8_gram29_left : Option (Grid 12) := box6980_8_gram29_leftRows.map Grid.ofRows
private theorem box6980_8_gram29_left_eq : splitChild? row6980Orientation.signs box6980_8_gram29_run0 0 0 1 5 (-22229558519181) false = box6980_8_gram29_left := by decide +kernel

private def box6980_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram29_run0 0 0 1 5 (-22229558519181) true).map Grid.toRows)
private def box6980_8_gram29_right : Option (Grid 12) := box6980_8_gram29_rightRows.map Grid.ofRows
private theorem box6980_8_gram29_right_eq : splitChild? row6980Orientation.signs box6980_8_gram29_run0 0 0 1 5 (-22229558519181) true = box6980_8_gram29_right := by decide +kernel

private def box6980_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram29_left.bind (run row6980Orientation.signs 8 0x654164b954989685954384316521b470217054989385867370637453815395437651725195415431))).map Grid.toRows)
private def box6980_8_gram30_run0 : Option (Grid 12) := box6980_8_gram30_run0Rows.map Grid.ofRows
private theorem box6980_8_gram30_run0_eq : (box6980_8_gram29_left.bind (run row6980Orientation.signs 8 0x654164b954989685954384316521b470217054989385867370637453815395437651725195415431)) = box6980_8_gram30_run0 := by decide +kernel

private def box6980_8_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram30_run0.bind (run row6980Orientation.signs 8 0x654164b954989685954384316521b4702170549893858673))).map Grid.toRows)
private def box6980_8_gram30_run8 : Option (Grid 12) := box6980_8_gram30_run8Rows.map Grid.ofRows
private theorem box6980_8_gram30_run8_eq : (box6980_8_gram30_run0.bind (run row6980Orientation.signs 8 0x654164b954989685954384316521b4702170549893858673)) = box6980_8_gram30_run8 := by decide +kernel

private def box6980_8_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram30_run8.bind (run row6980Orientation.signs 4 0x654164b954989685))).map Grid.toRows)
private def box6980_8_gram30_run16 : Option (Grid 12) := box6980_8_gram30_run16Rows.map Grid.ofRows
private theorem box6980_8_gram30_run16_eq : (box6980_8_gram30_run8.bind (run row6980Orientation.signs 4 0x654164b954989685)) = box6980_8_gram30_run16 := by decide +kernel

private theorem box6980_8_gram30_run : box6980_8_gram29_left.bind (run row6980Orientation.signs 20 0x654164b954989685954384316521b470217054989385867370637453815395437651725195415431) = box6980_8_gram30_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x654164b954989685954384316521b470217054989385867370637453815395437651725195415431 box6980_8_gram30_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x654164b954989685954384316521b4702170549893858673 box6980_8_gram30_run8_eq (box6980_8_gram30_run16_eq))

def box6980_8_gram30 : Tree 12 := .close 20 0x654164b954989685954384316521b470217054989385867370637453815395437651725195415431
private theorem box6980_8_gram30_checked : box6980_8_gram30.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram30_run (by decide +kernel)

private def box6980_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram29_right.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b062765174516451725160519541543150316521))).map Grid.toRows)
private def box6980_8_gram31_run0 : Option (Grid 12) := box6980_8_gram31_run0Rows.map Grid.ofRows
private theorem box6980_8_gram31_run0_eq : (box6980_8_gram29_right.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b062765174516451725160519541543150316521)) = box6980_8_gram31_run0 := by decide +kernel

private def box6980_8_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram31_run0.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b0627651))).map Grid.toRows)
private def box6980_8_gram31_run8 : Option (Grid 12) := box6980_8_gram31_run8Rows.map Grid.ofRows
private theorem box6980_8_gram31_run8_eq : (box6980_8_gram31_run0.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b0627651)) = box6980_8_gram31_run8 := by decide +kernel

private def box6980_8_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram31_run8.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270))).map Grid.toRows)
private def box6980_8_gram31_run16 : Option (Grid 12) := box6980_8_gram31_run16Rows.map Grid.ofRows
private theorem box6980_8_gram31_run16_eq : (box6980_8_gram31_run8.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270)) = box6980_8_gram31_run16 := by decide +kernel

private def box6980_8_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram31_run16.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285))).map Grid.toRows)
private def box6980_8_gram31_run24 : Option (Grid 12) := box6980_8_gram31_run24Rows.map Grid.ofRows
private theorem box6980_8_gram31_run24_eq : (box6980_8_gram31_run16.bind (run row6980Orientation.signs 8 0x409884658094845390729052974254614230321064b954984298978596859285)) = box6980_8_gram31_run24 := by decide +kernel

private def box6980_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram31_run24.bind (run row6980Orientation.signs 8 0x40988465809484539072905297425461))).map Grid.toRows)
private def box6980_8_gram31_run32 : Option (Grid 12) := box6980_8_gram31_run32Rows.map Grid.ofRows
private theorem box6980_8_gram31_run32_eq : (box6980_8_gram31_run24.bind (run row6980Orientation.signs 8 0x40988465809484539072905297425461)) = box6980_8_gram31_run32 := by decide +kernel

private theorem box6980_8_gram31_run : box6980_8_gram29_right.bind (run row6980Orientation.signs 40 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b062765174516451725160519541543150316521) = box6980_8_gram31_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b062765174516451725160519541543150316521 box6980_8_gram31_run0_eq (run_from_eq row6980Orientation.signs 8 24 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b0627651 box6980_8_gram31_run8_eq (run_from_eq row6980Orientation.signs 8 16 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270 box6980_8_gram31_run16_eq (run_from_eq row6980Orientation.signs 8 8 0x409884658094845390729052974254614230321064b954984298978596859285 box6980_8_gram31_run24_eq (box6980_8_gram31_run32_eq))))

def box6980_8_gram31 : Tree 12 := .close 40 0x409884658094845390729052974254614230321064b954984298978596859285826586739543326176516521b4708270217054989385706361539543b062765174516451725160519541543150316521
private theorem box6980_8_gram31_checked : box6980_8_gram31.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram31_run (by decide +kernel)

def box6980_8_gram29 : Tree 12 := .split 6 0x914354869384843140316430 1 5 (-22229558519181) box6980_8_gram30 box6980_8_gram31
private theorem box6980_8_gram29_checked : box6980_8_gram29.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram29_run box6980_8_gram29_left_eq box6980_8_gram29_right_eq box6980_8_gram30_checked box6980_8_gram31_checked

def box6980_8_gram17 : Tree 12 := .split 18 0xb062b2868270217050727251217072514270217074838673706376518431875381536153 3 4 (45045204046023) box6980_8_gram18 box6980_8_gram29
private theorem box6980_8_gram17_checked : box6980_8_gram17.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram17_run box6980_8_gram17_left_eq box6980_8_gram17_right_eq box6980_8_gram18_checked box6980_8_gram29_checked

def box6980_8_gram15 : Tree 12 := .split 2 0x42105361 3 5 (-103475980637136) box6980_8_gram16 box6980_8_gram17
private theorem box6980_8_gram15_checked : box6980_8_gram15.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram15_run box6980_8_gram15_left_eq box6980_8_gram15_right_eq box6980_8_gram16_checked box6980_8_gram17_checked

private def box6980_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram14_right.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b58670636153536176517251217070636153536176517251))).map Grid.toRows)
private def box6980_8_gram32_run0 : Option (Grid 12) := box6980_8_gram32_run0Rows.map Grid.ofRows
private theorem box6980_8_gram32_run0_eq : (box6980_8_gram14_right.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b58670636153536176517251217070636153536176517251)) = box6980_8_gram32_run0 := by decide +kernel

private def box6980_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_run0.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b586706361535361))).map Grid.toRows)
private def box6980_8_gram32_run8 : Option (Grid 12) := box6980_8_gram32_run8Rows.map Grid.ofRows
private theorem box6980_8_gram32_run8_eq : (box6980_8_gram32_run0.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b586706361535361)) = box6980_8_gram32_run8 := by decide +kernel

private def box6980_8_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_run8.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b1527152725121707063875361537152536176517251217061537152))).map Grid.toRows)
private def box6980_8_gram32_run16 : Option (Grid 12) := box6980_8_gram32_run16Rows.map Grid.ofRows
private theorem box6980_8_gram32_run16_eq : (box6980_8_gram32_run8.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b1527152725121707063875361537152536176517251217061537152)) = box6980_8_gram32_run16 := by decide +kernel

private def box6980_8_gram32_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_run16.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753))).map Grid.toRows)
private def box6980_8_gram32_run24 : Option (Grid 12) := box6980_8_gram32_run24Rows.map Grid.ofRows
private theorem box6980_8_gram32_run24_eq : (box6980_8_gram32_run16.bind (run row6980Orientation.signs 8 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753)) = box6980_8_gram32_run24 := by decide +kernel

private def box6980_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_run24.bind (run row6980Orientation.signs 8 0x7063715276517251217070637152765172512170706371527651))).map Grid.toRows)
private def box6980_8_gram32_run32 : Option (Grid 12) := box6980_8_gram32_run32Rows.map Grid.ofRows
private theorem box6980_8_gram32_run32_eq : (box6980_8_gram32_run24.bind (run row6980Orientation.signs 8 0x7063715276517251217070637152765172512170706371527651)) = box6980_8_gram32_run32 := by decide +kernel

private def box6980_8_gram32_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_run32.bind (run row6980Orientation.signs 5 0x70637152765172512170))).map Grid.toRows)
private def box6980_8_gram32_run40 : Option (Grid 12) := box6980_8_gram32_run40Rows.map Grid.ofRows
private theorem box6980_8_gram32_run40_eq : (box6980_8_gram32_run32.bind (run row6980Orientation.signs 5 0x70637152765172512170)) = box6980_8_gram32_run40 := by decide +kernel

private theorem box6980_8_gram32_run : box6980_8_gram14_right.bind (run row6980Orientation.signs 45 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b58670636153536176517251217070636153536176517251) = box6980_8_gram32_run40 :=
  run_from_eq row6980Orientation.signs 8 37 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b58670636153536176517251217070636153536176517251 box6980_8_gram32_run0_eq (run_from_eq row6980Orientation.signs 8 29 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b586706361535361 box6980_8_gram32_run8_eq (run_from_eq row6980Orientation.signs 8 21 0x706371527651725121707063715276517251217070637152765172512170b1527152725121707063875361537152536176517251217061537152 box6980_8_gram32_run16_eq (run_from_eq row6980Orientation.signs 8 13 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753 box6980_8_gram32_run24_eq (run_from_eq row6980Orientation.signs 8 5 0x7063715276517251217070637152765172512170706371527651 box6980_8_gram32_run32_eq (box6980_8_gram32_run40_eq)))))

private def box6980_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram32_run40 0 0 3 4 (45045204046023) false).map Grid.toRows)
private def box6980_8_gram32_left : Option (Grid 12) := box6980_8_gram32_leftRows.map Grid.ofRows
private theorem box6980_8_gram32_left_eq : splitChild? row6980Orientation.signs box6980_8_gram32_run40 0 0 3 4 (45045204046023) false = box6980_8_gram32_left := by decide +kernel

private def box6980_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram32_run40 0 0 3 4 (45045204046023) true).map Grid.toRows)
private def box6980_8_gram32_right : Option (Grid 12) := box6980_8_gram32_rightRows.map Grid.ofRows
private theorem box6980_8_gram32_right_eq : splitChild? row6980Orientation.signs box6980_8_gram32_run40 0 0 3 4 (45045204046023) true = box6980_8_gram32_right := by decide +kernel

private def box6980_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_left.bind (run row6980Orientation.signs 1 0x4031))).map Grid.toRows)
private def box6980_8_gram33_run0 : Option (Grid 12) := box6980_8_gram33_run0Rows.map Grid.ofRows
private theorem box6980_8_gram33_run0_eq : (box6980_8_gram32_left.bind (run row6980Orientation.signs 1 0x4031)) = box6980_8_gram33_run0 := by decide +kernel

private theorem box6980_8_gram33_run : box6980_8_gram32_left.bind (run row6980Orientation.signs 1 0x4031) = box6980_8_gram33_run0 :=
  box6980_8_gram33_run0_eq

private def box6980_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram33_run0 0 0 3 5 (-92508397503093) false).map Grid.toRows)
private def box6980_8_gram33_left : Option (Grid 12) := box6980_8_gram33_leftRows.map Grid.ofRows
private theorem box6980_8_gram33_left_eq : splitChild? row6980Orientation.signs box6980_8_gram33_run0 0 0 3 5 (-92508397503093) false = box6980_8_gram33_left := by decide +kernel

private def box6980_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram33_run0 0 0 3 5 (-92508397503093) true).map Grid.toRows)
private def box6980_8_gram33_right : Option (Grid 12) := box6980_8_gram33_rightRows.map Grid.ofRows
private theorem box6980_8_gram33_right_eq : splitChild? row6980Orientation.signs box6980_8_gram33_run0 0 0 3 5 (-92508397503093) true = box6980_8_gram33_right := by decide +kernel

private def box6980_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram33_left.bind (run row6980Orientation.signs 8 0x6510615350626052536150616531603151636153))).map Grid.toRows)
private def box6980_8_gram34_run0 : Option (Grid 12) := box6980_8_gram34_run0Rows.map Grid.ofRows
private theorem box6980_8_gram34_run0_eq : (box6980_8_gram33_left.bind (run row6980Orientation.signs 8 0x6510615350626052536150616531603151636153)) = box6980_8_gram34_run0 := by decide +kernel

private def box6980_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram34_run0.bind (run row6980Orientation.signs 2 0x65106153))).map Grid.toRows)
private def box6980_8_gram34_run8 : Option (Grid 12) := box6980_8_gram34_run8Rows.map Grid.ofRows
private theorem box6980_8_gram34_run8_eq : (box6980_8_gram34_run0.bind (run row6980Orientation.signs 2 0x65106153)) = box6980_8_gram34_run8 := by decide +kernel

private theorem box6980_8_gram34_run : box6980_8_gram33_left.bind (run row6980Orientation.signs 10 0x6510615350626052536150616531603151636153) = box6980_8_gram34_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x6510615350626052536150616531603151636153 box6980_8_gram34_run0_eq (box6980_8_gram34_run8_eq)

def box6980_8_gram34 : Tree 12 := .close 10 0x6510615350626052536150616531603151636153
private theorem box6980_8_gram34_checked : box6980_8_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram34_run (by decide +kernel)

private def box6980_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram33_right.bind (run row6980Orientation.signs 8 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152a07172512170a1747063875376536153))).map Grid.toRows)
private def box6980_8_gram35_run0 : Option (Grid 12) := box6980_8_gram35_run0Rows.map Grid.ofRows
private theorem box6980_8_gram35_run0_eq : (box6980_8_gram33_right.bind (run row6980Orientation.signs 8 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152a07172512170a1747063875376536153)) = box6980_8_gram35_run0 := by decide +kernel

private def box6980_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram35_run0.bind (run row6980Orientation.signs 8 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152))).map Grid.toRows)
private def box6980_8_gram35_run8 : Option (Grid 12) := box6980_8_gram35_run8Rows.map Grid.ofRows
private theorem box6980_8_gram35_run8_eq : (box6980_8_gram35_run0.bind (run row6980Orientation.signs 8 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152)) = box6980_8_gram35_run8 := by decide +kernel

private def box6980_8_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram35_run8.bind (run row6980Orientation.signs 8 0xa1747152725121707152725174317421217042307152326172512170715272512170))).map Grid.toRows)
private def box6980_8_gram35_run16 : Option (Grid 12) := box6980_8_gram35_run16Rows.map Grid.ofRows
private theorem box6980_8_gram35_run16_eq : (box6980_8_gram35_run8.bind (run row6980Orientation.signs 8 0xa1747152725121707152725174317421217042307152326172512170715272512170)) = box6980_8_gram35_run16 := by decide +kernel

private def box6980_8_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram35_run16.bind (run row6980Orientation.signs 8 0xa17471527251217071527251743174212170))).map Grid.toRows)
private def box6980_8_gram35_run24 : Option (Grid 12) := box6980_8_gram35_run24Rows.map Grid.ofRows
private theorem box6980_8_gram35_run24_eq : (box6980_8_gram35_run16.bind (run row6980Orientation.signs 8 0xa17471527251217071527251743174212170)) = box6980_8_gram35_run24 := by decide +kernel

private def box6980_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram35_run24.bind (run row6980Orientation.signs 1 0xa174))).map Grid.toRows)
private def box6980_8_gram35_run32 : Option (Grid 12) := box6980_8_gram35_run32Rows.map Grid.ofRows
private theorem box6980_8_gram35_run32_eq : (box6980_8_gram35_run24.bind (run row6980Orientation.signs 1 0xa174)) = box6980_8_gram35_run32 := by decide +kernel

private theorem box6980_8_gram35_run : box6980_8_gram33_right.bind (run row6980Orientation.signs 33 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152a07172512170a1747063875376536153) = box6980_8_gram35_run32 :=
  run_from_eq row6980Orientation.signs 8 25 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152a07172512170a1747063875376536153 box6980_8_gram35_run0_eq (run_from_eq row6980Orientation.signs 8 17 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152 box6980_8_gram35_run8_eq (run_from_eq row6980Orientation.signs 8 9 0xa1747152725121707152725174317421217042307152326172512170715272512170 box6980_8_gram35_run16_eq (run_from_eq row6980Orientation.signs 8 1 0xa17471527251217071527251743174212170 box6980_8_gram35_run24_eq (box6980_8_gram35_run32_eq))))

private def box6980_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram35_run32 0 0 1 5 (6523217782766) false).map Grid.toRows)
private def box6980_8_gram35_left : Option (Grid 12) := box6980_8_gram35_leftRows.map Grid.ofRows
private theorem box6980_8_gram35_left_eq : splitChild? row6980Orientation.signs box6980_8_gram35_run32 0 0 1 5 (6523217782766) false = box6980_8_gram35_left := by decide +kernel

private def box6980_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram35_run32 0 0 1 5 (6523217782766) true).map Grid.toRows)
private def box6980_8_gram35_right : Option (Grid 12) := box6980_8_gram35_rightRows.map Grid.ofRows
private theorem box6980_8_gram35_right_eq : splitChild? row6980Orientation.signs box6980_8_gram35_run32 0 0 1 5 (6523217782766) true = box6980_8_gram35_right := by decide +kernel

private def box6980_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram35_left.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a1747183867370638153507271526052a57176517251743150312170))).map Grid.toRows)
private def box6980_8_gram36_run0 : Option (Grid 12) := box6980_8_gram36_run0Rows.map Grid.ofRows
private theorem box6980_8_gram36_run0_eq : (box6980_8_gram35_left.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a1747183867370638153507271526052a57176517251743150312170)) = box6980_8_gram36_run0 := by decide +kernel

private def box6980_8_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run0.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a17471838673706381535072))).map Grid.toRows)
private def box6980_8_gram36_run8 : Option (Grid 12) := box6980_8_gram36_run8Rows.map Grid.ofRows
private theorem box6980_8_gram36_run8_eq : (box6980_8_gram36_run0.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a17471838673706381535072)) = box6980_8_gram36_run8 := by decide +kernel

private def box6980_8_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run8.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a251725160518431743165218270))).map Grid.toRows)
private def box6980_8_gram36_run16 : Option (Grid 12) := box6980_8_gram36_run16Rows.map Grid.ofRows
private theorem box6980_8_gram36_run16_eq : (box6980_8_gram36_run8.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a251725160518431743165218270)) = box6980_8_gram36_run16 := by decide +kernel

private def box6980_8_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run16.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a651))).map Grid.toRows)
private def box6980_8_gram36_run24 : Option (Grid 12) := box6980_8_gram36_run24Rows.map Grid.ofRows
private theorem box6980_8_gram36_run24_eq : (box6980_8_gram36_run16.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a651)) = box6980_8_gram36_run24 := by decide +kernel

private def box6980_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run24.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4))).map Grid.toRows)
private def box6980_8_gram36_run32 : Option (Grid 12) := box6980_8_gram36_run32Rows.map Grid.ofRows
private theorem box6980_8_gram36_run32_eq : (box6980_8_gram36_run24.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4)) = box6980_8_gram36_run32 := by decide +kernel

private def box6980_8_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run32.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521))).map Grid.toRows)
private def box6980_8_gram36_run40 : Option (Grid 12) := box6980_8_gram36_run40Rows.map Grid.ofRows
private theorem box6980_8_gram36_run40_eq : (box6980_8_gram36_run32.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521)) = box6980_8_gram36_run40 := by decide +kernel

private def box6980_8_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run40.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152))).map Grid.toRows)
private def box6980_8_gram36_run48 : Option (Grid 12) := box6980_8_gram36_run48Rows.map Grid.ofRows
private theorem box6980_8_gram36_run48_eq : (box6980_8_gram36_run40.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152)) = box6980_8_gram36_run48 := by decide +kernel

private def box6980_8_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run48.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275))).map Grid.toRows)
private def box6980_8_gram36_run56 : Option (Grid 12) := box6980_8_gram36_run56Rows.map Grid.ofRows
private theorem box6980_8_gram36_run56_eq : (box6980_8_gram36_run48.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275)) = box6980_8_gram36_run56 := by decide +kernel

private def box6980_8_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run56.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251))).map Grid.toRows)
private def box6980_8_gram36_run64 : Option (Grid 12) := box6980_8_gram36_run64Rows.map Grid.ofRows
private theorem box6980_8_gram36_run64_eq : (box6980_8_gram36_run56.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251)) = box6980_8_gram36_run64 := by decide +kernel

private def box6980_8_gram36_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run64.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172))).map Grid.toRows)
private def box6980_8_gram36_run72 : Option (Grid 12) := box6980_8_gram36_run72Rows.map Grid.ofRows
private theorem box6980_8_gram36_run72_eq : (box6980_8_gram36_run64.bind (run row6980Orientation.signs 8 0xb152b2a1b571b561b721b1a4a17474a2a172)) = box6980_8_gram36_run72 := by decide +kernel

private def box6980_8_gram36_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram36_run72.bind (run row6980Orientation.signs 1 0xb152))).map Grid.toRows)
private def box6980_8_gram36_run80 : Option (Grid 12) := box6980_8_gram36_run80Rows.map Grid.ofRows
private theorem box6980_8_gram36_run80_eq : (box6980_8_gram36_run72.bind (run row6980Orientation.signs 1 0xb152)) = box6980_8_gram36_run80 := by decide +kernel

private theorem box6980_8_gram36_run : box6980_8_gram35_left.bind (run row6980Orientation.signs 81 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a1747183867370638153507271526052a57176517251743150312170) = box6980_8_gram36_run80 :=
  run_from_eq row6980Orientation.signs 8 73 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a1747183867370638153507271526052a57176517251743150312170 box6980_8_gram36_run0_eq (run_from_eq row6980Orientation.signs 8 65 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a17471838673706381535072 box6980_8_gram36_run8_eq (run_from_eq row6980Orientation.signs 8 57 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a251725160518431743165218270 box6980_8_gram36_run16_eq (run_from_eq row6980Orientation.signs 8 49 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a651 box6980_8_gram36_run24_eq (run_from_eq row6980Orientation.signs 8 41 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4 box6980_8_gram36_run32_eq (run_from_eq row6980Orientation.signs 8 33 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521 box6980_8_gram36_run40_eq (run_from_eq row6980Orientation.signs 8 25 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152 box6980_8_gram36_run48_eq (run_from_eq row6980Orientation.signs 8 17 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275 box6980_8_gram36_run56_eq (run_from_eq row6980Orientation.signs 8 9 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251 box6980_8_gram36_run64_eq (run_from_eq row6980Orientation.signs 8 1 0xb152b2a1b571b561b721b1a4a17474a2a172 box6980_8_gram36_run72_eq (box6980_8_gram36_run80_eq))))))))))

def box6980_8_gram36 : Tree 12 := .close 81 0xb152b2a1b571b561b721b1a4a17474a2a172b432b2a1a271b4616451b35172513251652154212170423042a7a2b6b2863275b165b1a4a17486737063a172b5627152b5a1a571b461a6517651725174316521827021706430a2b6b286a176b165b1a4a174748370637653b5627152a571a6517651a2517251605184317431652182702170b586a1747183867370638153507271526052a57176517251743150312170
private theorem box6980_8_gram36_checked : box6980_8_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram36_run (by decide +kernel)

private def box6980_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram35_right.bind (run row6980Orientation.signs 8 0x621021756153615260527251605150316521))).map Grid.toRows)
private def box6980_8_gram37_run0 : Option (Grid 12) := box6980_8_gram37_run0Rows.map Grid.ofRows
private theorem box6980_8_gram37_run0_eq : (box6980_8_gram35_right.bind (run row6980Orientation.signs 8 0x621021756153615260527251605150316521)) = box6980_8_gram37_run0 := by decide +kernel

private def box6980_8_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram37_run0.bind (run row6980Orientation.signs 1 0x6210))).map Grid.toRows)
private def box6980_8_gram37_run8 : Option (Grid 12) := box6980_8_gram37_run8Rows.map Grid.ofRows
private theorem box6980_8_gram37_run8_eq : (box6980_8_gram37_run0.bind (run row6980Orientation.signs 1 0x6210)) = box6980_8_gram37_run8 := by decide +kernel

private theorem box6980_8_gram37_run : box6980_8_gram35_right.bind (run row6980Orientation.signs 9 0x621021756153615260527251605150316521) = box6980_8_gram37_run8 :=
  run_from_eq row6980Orientation.signs 8 1 0x621021756153615260527251605150316521 box6980_8_gram37_run0_eq (box6980_8_gram37_run8_eq)

def box6980_8_gram37 : Tree 12 := .close 9 0x621021756153615260527251605150316521
private theorem box6980_8_gram37_checked : box6980_8_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram37_run (by decide +kernel)

def box6980_8_gram35 : Tree 12 := .split 33 0xa174715272512170715272517431742121704230715232617251217071527251217071527251217072517152a27021707152a07172512170a1747063875376536153 1 5 (6523217782766) box6980_8_gram36 box6980_8_gram37
private theorem box6980_8_gram35_checked : box6980_8_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram35_run box6980_8_gram35_left_eq box6980_8_gram35_right_eq box6980_8_gram36_checked box6980_8_gram37_checked

def box6980_8_gram33 : Tree 12 := .split 1 0x4031 3 5 (-92508397503093) box6980_8_gram34 box6980_8_gram35
private theorem box6980_8_gram33_checked : box6980_8_gram33.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram32_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram33_run box6980_8_gram33_left_eq box6980_8_gram33_right_eq box6980_8_gram34_checked box6980_8_gram35_checked

private def box6980_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram32_right.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072b5627152765172519041403165212170))).map Grid.toRows)
private def box6980_8_gram38_run0 : Option (Grid 12) := box6980_8_gram38_run0Rows.map Grid.ofRows
private theorem box6980_8_gram38_run0_eq : (box6980_8_gram32_right.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072b5627152765172519041403165212170)) = box6980_8_gram38_run0 := by decide +kernel

private def box6980_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run0.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072))).map Grid.toRows)
private def box6980_8_gram38_run8 : Option (Grid 12) := box6980_8_gram38_run8Rows.map Grid.ofRows
private theorem box6980_8_gram38_run8_eq : (box6980_8_gram38_run0.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072)) = box6980_8_gram38_run8 := by decide +kernel

private def box6980_8_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run8.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b4617651645172515431))).map Grid.toRows)
private def box6980_8_gram38_run16 : Option (Grid 12) := box6980_8_gram38_run16Rows.map Grid.ofRows
private theorem box6980_8_gram38_run16_eq : (box6980_8_gram38_run8.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b4617651645172515431)) = box6980_8_gram38_run16 := by decide +kernel

private def box6980_8_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run16.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174))).map Grid.toRows)
private def box6980_8_gram38_run24 : Option (Grid 12) := box6980_8_gram38_run24Rows.map Grid.ofRows
private theorem box6980_8_gram38_run24_eq : (box6980_8_gram38_run16.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174)) = box6980_8_gram38_run24 := by decide +kernel

private def box6980_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run24.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a5717651))).map Grid.toRows)
private def box6980_8_gram38_run32 : Option (Grid 12) := box6980_8_gram38_run32Rows.map Grid.ofRows
private theorem box6980_8_gram38_run32_eq : (box6980_8_gram38_run24.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a5717651)) = box6980_8_gram38_run32 := by decide +kernel

private def box6980_8_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run32.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086))).map Grid.toRows)
private def box6980_8_gram38_run40 : Option (Grid 12) := box6980_8_gram38_run40Rows.map Grid.ofRows
private theorem box6980_8_gram38_run40_eq : (box6980_8_gram38_run32.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086)) = box6980_8_gram38_run40 := by decide +kernel

private def box6980_8_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run40.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a651765172516051))).map Grid.toRows)
private def box6980_8_gram38_run48 : Option (Grid 12) := box6980_8_gram38_run48Rows.map Grid.ofRows
private theorem box6980_8_gram38_run48_eq : (box6980_8_gram38_run40.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a651765172516051)) = box6980_8_gram38_run48 := by decide +kernel

private def box6980_8_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run48.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a17486737063))).map Grid.toRows)
private def box6980_8_gram38_run56 : Option (Grid 12) := box6980_8_gram38_run56Rows.map Grid.ofRows
private theorem box6980_8_gram38_run56_eq : (box6980_8_gram38_run48.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a17486737063)) = box6980_8_gram38_run56 := by decide +kernel

private def box6980_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run56.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b47082702170))).map Grid.toRows)
private def box6980_8_gram38_run64 : Option (Grid 12) := box6980_8_gram38_run64Rows.map Grid.ofRows
private theorem box6980_8_gram38_run64_eq : (box6980_8_gram38_run56.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b47082702170)) = box6980_8_gram38_run64 := by decide +kernel

private def box6980_8_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run64.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571))).map Grid.toRows)
private def box6980_8_gram38_run72 : Option (Grid 12) := box6980_8_gram38_run72Rows.map Grid.ofRows
private theorem box6980_8_gram38_run72_eq : (box6980_8_gram38_run64.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571)) = box6980_8_gram38_run72 := by decide +kernel

private def box6980_8_gram38_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run72.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a174))).map Grid.toRows)
private def box6980_8_gram38_run80 : Option (Grid 12) := box6980_8_gram38_run80Rows.map Grid.ofRows
private theorem box6980_8_gram38_run80_eq : (box6980_8_gram38_run72.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a174)) = box6980_8_gram38_run80 := by decide +kernel

private def box6980_8_gram38_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run80.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b47082702170))).map Grid.toRows)
private def box6980_8_gram38_run88 : Option (Grid 12) := box6980_8_gram38_run88Rows.map Grid.ofRows
private theorem box6980_8_gram38_run88_eq : (box6980_8_gram38_run80.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b47082702170)) = box6980_8_gram38_run88 := by decide +kernel

private def box6980_8_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run88.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152))).map Grid.toRows)
private def box6980_8_gram38_run96 : Option (Grid 12) := box6980_8_gram38_run96Rows.map Grid.ofRows
private theorem box6980_8_gram38_run96_eq : (box6980_8_gram38_run88.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152)) = box6980_8_gram38_run96 := by decide +kernel

private def box6980_8_gram38_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run96.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174))).map Grid.toRows)
private def box6980_8_gram38_run104 : Option (Grid 12) := box6980_8_gram38_run104Rows.map Grid.ofRows
private theorem box6980_8_gram38_run104_eq : (box6980_8_gram38_run96.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174)) = box6980_8_gram38_run104 := by decide +kernel

private def box6980_8_gram38_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run104.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b470))).map Grid.toRows)
private def box6980_8_gram38_run112 : Option (Grid 12) := box6980_8_gram38_run112Rows.map Grid.ofRows
private theorem box6980_8_gram38_run112_eq : (box6980_8_gram38_run104.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b470)) = box6980_8_gram38_run112 := by decide +kernel

private def box6980_8_gram38_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run112.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a57192719071))).map Grid.toRows)
private def box6980_8_gram38_run120 : Option (Grid 12) := box6980_8_gram38_run120Rows.map Grid.ofRows
private theorem box6980_8_gram38_run120_eq : (box6980_8_gram38_run112.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a57192719071)) = box6980_8_gram38_run120 := by decide +kernel

private def box6980_8_gram38_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run120.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063))).map Grid.toRows)
private def box6980_8_gram38_run128 : Option (Grid 12) := box6980_8_gram38_run128Rows.map Grid.ofRows
private theorem box6980_8_gram38_run128_eq : (box6980_8_gram38_run120.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063)) = box6980_8_gram38_run128 := by decide +kernel

private def box6980_8_gram38_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run128.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b470827021705460))).map Grid.toRows)
private def box6980_8_gram38_run136 : Option (Grid 12) := box6980_8_gram38_run136Rows.map Grid.ofRows
private theorem box6980_8_gram38_run136_eq : (box6980_8_gram38_run128.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b470827021705460)) = box6980_8_gram38_run136 := by decide +kernel

private def box6980_8_gram38_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run136.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a651))).map Grid.toRows)
private def box6980_8_gram38_run144 : Option (Grid 12) := box6980_8_gram38_run144Rows.map Grid.ofRows
private theorem box6980_8_gram38_run144_eq : (box6980_8_gram38_run136.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a651)) = box6980_8_gram38_run144 := by decide +kernel

private def box6980_8_gram38_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run144.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba))).map Grid.toRows)
private def box6980_8_gram38_run152 : Option (Grid 12) := box6980_8_gram38_run152Rows.map Grid.ofRows
private theorem box6980_8_gram38_run152_eq : (box6980_8_gram38_run144.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba)) = box6980_8_gram38_run152 := by decide +kernel

private def box6980_8_gram38_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run152.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170))).map Grid.toRows)
private def box6980_8_gram38_run160 : Option (Grid 12) := box6980_8_gram38_run160Rows.map Grid.ofRows
private theorem box6980_8_gram38_run160_eq : (box6980_8_gram38_run152.bind (run row6980Orientation.signs 8 0x64bab4655483849090729271907172519785706395439143904391722170)) = box6980_8_gram38_run160 := by decide +kernel

private def box6980_8_gram38_run168Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_run160.bind (run row6980Orientation.signs 7 0x64bab46554838490907292719071))).map Grid.toRows)
private def box6980_8_gram38_run168 : Option (Grid 12) := box6980_8_gram38_run168Rows.map Grid.ofRows
private theorem box6980_8_gram38_run168_eq : (box6980_8_gram38_run160.bind (run row6980Orientation.signs 7 0x64bab46554838490907292719071)) = box6980_8_gram38_run168 := by decide +kernel

private theorem box6980_8_gram38_run : box6980_8_gram32_right.bind (run row6980Orientation.signs 175 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072b5627152765172519041403165212170) = box6980_8_gram38_run168 :=
  run_from_eq row6980Orientation.signs 8 167 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072b5627152765172519041403165212170 box6980_8_gram38_run0_eq (run_from_eq row6980Orientation.signs 8 159 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072 box6980_8_gram38_run8_eq (run_from_eq row6980Orientation.signs 8 151 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b4617651645172515431 box6980_8_gram38_run16_eq (run_from_eq row6980Orientation.signs 8 143 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174 box6980_8_gram38_run24_eq (run_from_eq row6980Orientation.signs 8 135 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a5717651 box6980_8_gram38_run32_eq (run_from_eq row6980Orientation.signs 8 127 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086 box6980_8_gram38_run40_eq (run_from_eq row6980Orientation.signs 8 119 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a651765172516051 box6980_8_gram38_run48_eq (run_from_eq row6980Orientation.signs 8 111 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a17486737063 box6980_8_gram38_run56_eq (run_from_eq row6980Orientation.signs 8 103 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b47082702170 box6980_8_gram38_run64_eq (run_from_eq row6980Orientation.signs 8 95 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571 box6980_8_gram38_run72_eq (run_from_eq row6980Orientation.signs 8 87 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a174 box6980_8_gram38_run80_eq (run_from_eq row6980Orientation.signs 8 79 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b47082702170 box6980_8_gram38_run88_eq (run_from_eq row6980Orientation.signs 8 71 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152 box6980_8_gram38_run96_eq (run_from_eq row6980Orientation.signs 8 63 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174 box6980_8_gram38_run104_eq (run_from_eq row6980Orientation.signs 8 55 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b470 box6980_8_gram38_run112_eq (run_from_eq row6980Orientation.signs 8 47 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a57192719071 box6980_8_gram38_run120_eq (run_from_eq row6980Orientation.signs 8 39 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063 box6980_8_gram38_run128_eq (run_from_eq row6980Orientation.signs 8 31 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b470827021705460 box6980_8_gram38_run136_eq (run_from_eq row6980Orientation.signs 8 23 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a651 box6980_8_gram38_run144_eq (run_from_eq row6980Orientation.signs 8 15 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba box6980_8_gram38_run152_eq (run_from_eq row6980Orientation.signs 8 7 0x64bab4655483849090729271907172519785706395439143904391722170 box6980_8_gram38_run160_eq (box6980_8_gram38_run168_eq)))))))))))))))))))))

private def box6980_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram38_run168 0 0 3 5 (-92508397503093) false).map Grid.toRows)
private def box6980_8_gram38_left : Option (Grid 12) := box6980_8_gram38_leftRows.map Grid.ofRows
private theorem box6980_8_gram38_left_eq : splitChild? row6980Orientation.signs box6980_8_gram38_run168 0 0 3 5 (-92508397503093) false = box6980_8_gram38_left := by decide +kernel

private def box6980_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram38_run168 0 0 3 5 (-92508397503093) true).map Grid.toRows)
private def box6980_8_gram38_right : Option (Grid 12) := box6980_8_gram38_rightRows.map Grid.ofRows
private theorem box6980_8_gram38_right_eq : splitChild? row6980Orientation.signs box6980_8_gram38_run168 0 0 3 5 (-92508397503093) true = box6980_8_gram38_right := by decide +kernel

private def box6980_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_left.bind (run row6980Orientation.signs 1 0x6540))).map Grid.toRows)
private def box6980_8_gram39_run0 : Option (Grid 12) := box6980_8_gram39_run0Rows.map Grid.ofRows
private theorem box6980_8_gram39_run0_eq : (box6980_8_gram38_left.bind (run row6980Orientation.signs 1 0x6540)) = box6980_8_gram39_run0 := by decide +kernel

private theorem box6980_8_gram39_run : box6980_8_gram38_left.bind (run row6980Orientation.signs 1 0x6540) = box6980_8_gram39_run0 :=
  box6980_8_gram39_run0_eq

def box6980_8_gram39 : Tree 12 := .close 1 0x6540
private theorem box6980_8_gram39_checked : box6980_8_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram39_run (by decide +kernel)

private def box6980_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram38_right.bind (run row6980Orientation.signs 1 0x6540))).map Grid.toRows)
private def box6980_8_gram40_run0 : Option (Grid 12) := box6980_8_gram40_run0Rows.map Grid.ofRows
private theorem box6980_8_gram40_run0_eq : (box6980_8_gram38_right.bind (run row6980Orientation.signs 1 0x6540)) = box6980_8_gram40_run0 := by decide +kernel

private theorem box6980_8_gram40_run : box6980_8_gram38_right.bind (run row6980Orientation.signs 1 0x6540) = box6980_8_gram40_run0 :=
  box6980_8_gram40_run0_eq

def box6980_8_gram40 : Tree 12 := .close 1 0x6540
private theorem box6980_8_gram40_checked : box6980_8_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram40_run (by decide +kernel)

def box6980_8_gram38 : Tree 12 := .split 175 0x64bab4655483849090729271907172519785706395439143904391722170546097859385954392436043546064ba4298938595439243604350727152a6517651725132516521b4708270217054607430423064ba429893858265a1747063954360435072b0627152a571927190713261a65176517251325184316521b47021705460743064bab28693858165a174867370639543604391725072b0627152a571a651765172516521b470827021705460743064bab286978593859285a17495648673706360435072b0627152a571a6517651645172516521b470827021705460743064bab2869685a174867370635072b0627152a571a6517651725160516521b470827021707430b286b0865086a174867370635072b0627152a571765172516051827021707430b2865086a174867370637152b461765164517251543154218270427021707430b16570635072b5627152765172519041403165212170 3 5 (-92508397503093) box6980_8_gram39 box6980_8_gram40
private theorem box6980_8_gram38_checked : box6980_8_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram32_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram38_run box6980_8_gram38_left_eq box6980_8_gram38_right_eq box6980_8_gram39_checked box6980_8_gram40_checked

def box6980_8_gram32 : Tree 12 := .split 45 0x706371527651725121707063715276517251217070637152765172512170b15271527251217070638753615371525361765172512170615371525361725121704210b58670636153536176517251217070636153536176517251 3 4 (45045204046023) box6980_8_gram33 box6980_8_gram38
private theorem box6980_8_gram32_checked : box6980_8_gram32.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram32_run box6980_8_gram32_left_eq box6980_8_gram32_right_eq box6980_8_gram33_checked box6980_8_gram38_checked

def box6980_8_gram14 : Tree 12 := .split 2 0x64314031 1 5 (-7853170368207) box6980_8_gram15 box6980_8_gram32
theorem box6980_8_gram14_checked : box6980_8_gram14.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram14_run box6980_8_gram14_left_eq box6980_8_gram14_right_eq box6980_8_gram15_checked box6980_8_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
