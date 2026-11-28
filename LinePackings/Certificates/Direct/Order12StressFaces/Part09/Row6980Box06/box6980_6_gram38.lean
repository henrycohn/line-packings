module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box06.Bounds

/-! # Gram checks for row 6980 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram12_right.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521827021305387728532758753827032105387728582657063875376216521827021705387728582658270875372516521))).map Grid.toRows)
private def box6980_6_gram38_run0 : Option (Grid 12) := box6980_6_gram38_run0Rows.map Grid.ofRows
private theorem box6980_6_gram38_run0_eq : (box6980_6_gram12_right.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521827021305387728532758753827032105387728582657063875376216521827021705387728582658270875372516521)) = box6980_6_gram38_run0 := by decide +kernel

private def box6980_6_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run0.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275827021303210728532758265706376216521827021303210728532758265706376216521827021303210538772853275826570638753762165218270213053877285327587538270321053877285826570638753762165218270))).map Grid.toRows)
private def box6980_6_gram38_run8 : Option (Grid 12) := box6980_6_gram38_run8Rows.map Grid.ofRows
private theorem box6980_6_gram38_run8_eq : (box6980_6_gram38_run0.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275827021303210728532758265706376216521827021303210728532758265706376216521827021303210538772853275826570638753762165218270213053877285327587538270321053877285826570638753762165218270)) = box6980_6_gram38_run8 := by decide +kernel

private def box6980_6_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run8.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210728532758270213032107285327582657063762165218270213032107285327582657063762165218270213032105387728532758265706387537621652182702130538772853275875382703210))).map Grid.toRows)
private def box6980_6_gram38_run16 : Option (Grid 12) := box6980_6_gram38_run16Rows.map Grid.ofRows
private theorem box6980_6_gram38_run16_eq : (box6980_6_gram38_run8.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210728532758270213032107285327582657063762165218270213032107285327582657063762165218270213032105387728532758265706387537621652182702130538772853275875382703210)) = box6980_6_gram38_run16 := by decide +kernel

private def box6980_6_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run16.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521))).map Grid.toRows)
private def box6980_6_gram38_run24 : Option (Grid 12) := box6980_6_gram38_run24Rows.map Grid.ofRows
private theorem box6980_6_gram38_run24_eq : (box6980_6_gram38_run16.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521)) = box6980_6_gram38_run24 := by decide +kernel

private def box6980_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run24.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275827021303210728532758265706376216521827021303210728532758265706376216521827021303210))).map Grid.toRows)
private def box6980_6_gram38_run32 : Option (Grid 12) := box6980_6_gram38_run32Rows.map Grid.ofRows
private theorem box6980_6_gram38_run32_eq : (box6980_6_gram38_run24.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275827021303210728532758265706376216521827021303210728532758265706376216521827021303210)) = box6980_6_gram38_run32 := by decide +kernel

private def box6980_6_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run32.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210728532758270213032107285327582657063762165218270213032107285))).map Grid.toRows)
private def box6980_6_gram38_run40 : Option (Grid 12) := box6980_6_gram38_run40Rows.map Grid.ofRows
private theorem box6980_6_gram38_run40_eq : (box6980_6_gram38_run32.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210728532758270213032107285327582657063762165218270213032107285)) = box6980_6_gram38_run40 := by decide +kernel

private def box6980_6_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run40.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582702130321072853275))).map Grid.toRows)
private def box6980_6_gram38_run48 : Option (Grid 12) := box6980_6_gram38_run48Rows.map Grid.ofRows
private theorem box6980_6_gram38_run48_eq : (box6980_6_gram38_run40.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582702130321072853275)) = box6980_6_gram38_run48 := by decide +kernel

private def box6980_6_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_run48.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130))).map Grid.toRows)
private def box6980_6_gram38_run56 : Option (Grid 12) := box6980_6_gram38_run56Rows.map Grid.ofRows
private theorem box6980_6_gram38_run56_eq : (box6980_6_gram38_run48.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130)) = box6980_6_gram38_run56 := by decide +kernel

private theorem box6980_6_gram38_run : box6980_6_gram12_right.bind (run row6980Orientation.signs 64 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521827021305387728532758753827032105387728582657063875376216521827021705387728582658270875372516521) = box6980_6_gram38_run56 :=
  run_from_eq row6980Orientation.signs 8 56 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521827021305387728532758753827032105387728582657063875376216521827021705387728582658270875372516521 box6980_6_gram38_run0_eq (run_from_eq row6980Orientation.signs 8 48 0x72853275826570637621652182702130321072853275827021303210728532758265706376216521827021303210728532758265706376216521827021303210538772853275826570638753762165218270213053877285327587538270321053877285826570638753762165218270 box6980_6_gram38_run8_eq (run_from_eq row6980Orientation.signs 8 40 0x728532758265706376216521827021303210728532758270213032107285327582657063762165218270213032107285327582657063762165218270213032105387728532758265706387537621652182702130538772853275875382703210 box6980_6_gram38_run16_eq (run_from_eq row6980Orientation.signs 8 32 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521 box6980_6_gram38_run24_eq (run_from_eq row6980Orientation.signs 8 24 0x72853275826570637621652182702130321072853275827021303210728532758265706376216521827021303210728532758265706376216521827021303210 box6980_6_gram38_run32_eq (run_from_eq row6980Orientation.signs 8 16 0x728532758265706376216521827021303210728532758270213032107285327582657063762165218270213032107285 box6980_6_gram38_run40_eq (run_from_eq row6980Orientation.signs 8 8 0x7285327582657063762165218270213032107285327582702130321072853275 box6980_6_gram38_run48_eq (box6980_6_gram38_run56_eq)))))))

private def box6980_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram38_run56 0 0 3 4 (66641564686244) false).map Grid.toRows)
private def box6980_6_gram38_left : Option (Grid 12) := box6980_6_gram38_leftRows.map Grid.ofRows
private theorem box6980_6_gram38_left_eq : splitChild? row6980Orientation.signs box6980_6_gram38_run56 0 0 3 4 (66641564686244) false = box6980_6_gram38_left := by decide +kernel

private def box6980_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram38_run56 0 0 3 4 (66641564686244) true).map Grid.toRows)
private def box6980_6_gram38_right : Option (Grid 12) := box6980_6_gram38_rightRows.map Grid.ofRows
private theorem box6980_6_gram38_right_eq : splitChild? row6980Orientation.signs box6980_6_gram38_run56 0 0 3 4 (66641564686244) true = box6980_6_gram38_right := by decide +kernel

private def box6980_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_left.bind (run row6980Orientation.signs 3 0x421064314031))).map Grid.toRows)
private def box6980_6_gram39_run0 : Option (Grid 12) := box6980_6_gram39_run0Rows.map Grid.ofRows
private theorem box6980_6_gram39_run0_eq : (box6980_6_gram38_left.bind (run row6980Orientation.signs 3 0x421064314031)) = box6980_6_gram39_run0 := by decide +kernel

private theorem box6980_6_gram39_run : box6980_6_gram38_left.bind (run row6980Orientation.signs 3 0x421064314031) = box6980_6_gram39_run0 :=
  box6980_6_gram39_run0_eq

private def box6980_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram39_run0 0 0 1 5 (-6297132446160) false).map Grid.toRows)
private def box6980_6_gram39_left : Option (Grid 12) := box6980_6_gram39_leftRows.map Grid.ofRows
private theorem box6980_6_gram39_left_eq : splitChild? row6980Orientation.signs box6980_6_gram39_run0 0 0 1 5 (-6297132446160) false = box6980_6_gram39_left := by decide +kernel

private def box6980_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram39_run0 0 0 1 5 (-6297132446160) true).map Grid.toRows)
private def box6980_6_gram39_right : Option (Grid 12) := box6980_6_gram39_rightRows.map Grid.ofRows
private theorem box6980_6_gram39_right_eq : splitChild? row6980Orientation.signs box6980_6_gram39_run0 0 0 1 5 (-6297132446160) true = box6980_6_gram39_right := by decide +kernel

private def box6980_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram39_left.bind (run row6980Orientation.signs 8 0x325121303210b28681758673715353713251762182702130321070638753715372513251213032102130321060525371765132515031))).map Grid.toRows)
private def box6980_6_gram40_run0 : Option (Grid 12) := box6980_6_gram40_run0Rows.map Grid.ofRows
private theorem box6980_6_gram40_run0_eq : (box6980_6_gram39_left.bind (run row6980Orientation.signs 8 0x325121303210b28681758673715353713251762182702130321070638753715372513251213032102130321060525371765132515031)) = box6980_6_gram40_run0 := by decide +kernel

private def box6980_6_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram40_run0.bind (run row6980Orientation.signs 8 0x325121303210b286817586737153537132517621827021303210706387537153725132512130))).map Grid.toRows)
private def box6980_6_gram40_run8 : Option (Grid 12) := box6980_6_gram40_run8Rows.map Grid.ofRows
private theorem box6980_6_gram40_run8_eq : (box6980_6_gram40_run0.bind (run row6980Orientation.signs 8 0x325121303210b286817586737153537132517621827021303210706387537153725132512130)) = box6980_6_gram40_run8 := by decide +kernel

private def box6980_6_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram40_run8.bind (run row6980Orientation.signs 8 0x325121303210b2868175867371535371325176218270))).map Grid.toRows)
private def box6980_6_gram40_run16 : Option (Grid 12) := box6980_6_gram40_run16Rows.map Grid.ofRows
private theorem box6980_6_gram40_run16_eq : (box6980_6_gram40_run8.bind (run row6980Orientation.signs 8 0x325121303210b2868175867371535371325176218270)) = box6980_6_gram40_run16 := by decide +kernel

private def box6980_6_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram40_run16.bind (run row6980Orientation.signs 3 0x325121303210))).map Grid.toRows)
private def box6980_6_gram40_run24 : Option (Grid 12) := box6980_6_gram40_run24Rows.map Grid.ofRows
private theorem box6980_6_gram40_run24_eq : (box6980_6_gram40_run16.bind (run row6980Orientation.signs 3 0x325121303210)) = box6980_6_gram40_run24 := by decide +kernel

private theorem box6980_6_gram40_run : box6980_6_gram39_left.bind (run row6980Orientation.signs 27 0x325121303210b28681758673715353713251762182702130321070638753715372513251213032102130321060525371765132515031) = box6980_6_gram40_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0x325121303210b28681758673715353713251762182702130321070638753715372513251213032102130321060525371765132515031 box6980_6_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 11 0x325121303210b286817586737153537132517621827021303210706387537153725132512130 box6980_6_gram40_run8_eq (run_from_eq row6980Orientation.signs 8 3 0x325121303210b2868175867371535371325176218270 box6980_6_gram40_run16_eq (box6980_6_gram40_run24_eq)))

private def box6980_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram40_run24 0 0 3 4 (43352836386111) false).map Grid.toRows)
private def box6980_6_gram40_left : Option (Grid 12) := box6980_6_gram40_leftRows.map Grid.ofRows
private theorem box6980_6_gram40_left_eq : splitChild? row6980Orientation.signs box6980_6_gram40_run24 0 0 3 4 (43352836386111) false = box6980_6_gram40_left := by decide +kernel

private def box6980_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram40_run24 0 0 3 4 (43352836386111) true).map Grid.toRows)
private def box6980_6_gram40_right : Option (Grid 12) := box6980_6_gram40_rightRows.map Grid.ofRows
private theorem box6980_6_gram40_right_eq : splitChild? row6980Orientation.signs box6980_6_gram40_run24 0 0 3 4 (43352836386111) true = box6980_6_gram40_right := by decide +kernel

private def box6980_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram40_left.bind (run row6980Orientation.signs 4 0x5072743140314230))).map Grid.toRows)
private def box6980_6_gram41_run0 : Option (Grid 12) := box6980_6_gram41_run0Rows.map Grid.ofRows
private theorem box6980_6_gram41_run0_eq : (box6980_6_gram40_left.bind (run row6980Orientation.signs 4 0x5072743140314230)) = box6980_6_gram41_run0 := by decide +kernel

private theorem box6980_6_gram41_run : box6980_6_gram40_left.bind (run row6980Orientation.signs 4 0x5072743140314230) = box6980_6_gram41_run0 :=
  box6980_6_gram41_run0_eq

private def box6980_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram41_run0 0 0 3 5 (-59259120547706) false).map Grid.toRows)
private def box6980_6_gram41_left : Option (Grid 12) := box6980_6_gram41_leftRows.map Grid.ofRows
private theorem box6980_6_gram41_left_eq : splitChild? row6980Orientation.signs box6980_6_gram41_run0 0 0 3 5 (-59259120547706) false = box6980_6_gram41_left := by decide +kernel

private def box6980_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram41_run0 0 0 3 5 (-59259120547706) true).map Grid.toRows)
private def box6980_6_gram41_right : Option (Grid 12) := box6980_6_gram41_rightRows.map Grid.ofRows
private theorem box6980_6_gram41_right_eq : splitChild? row6980Orientation.signs box6980_6_gram41_run0 0 0 3 5 (-59259120547706) true = box6980_6_gram41_right := by decide +kernel

private def box6980_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram41_left.bind (run row6980Orientation.signs 6 0xa571a071a174742187537153))).map Grid.toRows)
private def box6980_6_gram42_run0 : Option (Grid 12) := box6980_6_gram42_run0Rows.map Grid.ofRows
private theorem box6980_6_gram42_run0_eq : (box6980_6_gram41_left.bind (run row6980Orientation.signs 6 0xa571a071a174742187537153)) = box6980_6_gram42_run0 := by decide +kernel

private theorem box6980_6_gram42_run : box6980_6_gram41_left.bind (run row6980Orientation.signs 6 0xa571a071a174742187537153) = box6980_6_gram42_run0 :=
  box6980_6_gram42_run0_eq

private def box6980_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram42_run0 0 0 1 5 (-22078317271000) false).map Grid.toRows)
private def box6980_6_gram42_left : Option (Grid 12) := box6980_6_gram42_leftRows.map Grid.ofRows
private theorem box6980_6_gram42_left_eq : splitChild? row6980Orientation.signs box6980_6_gram42_run0 0 0 1 5 (-22078317271000) false = box6980_6_gram42_left := by decide +kernel

private def box6980_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_6_gram42_run0 0 0 1 5 (-22078317271000) true).map Grid.toRows)
private def box6980_6_gram42_right : Option (Grid 12) := box6980_6_gram42_rightRows.map Grid.ofRows
private theorem box6980_6_gram42_right_eq : splitChild? row6980Orientation.signs box6980_6_gram42_run0 0 0 1 5 (-22078317271000) true = box6980_6_gram42_right := by decide +kernel

private def box6980_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram42_left.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130a17471536153a5717251325150316521))).map Grid.toRows)
private def box6980_6_gram43_run0 : Option (Grid 12) := box6980_6_gram43_run0Rows.map Grid.ofRows
private theorem box6980_6_gram43_run0_eq : (box6980_6_gram42_left.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130a17471536153a5717251325150316521)) = box6980_6_gram43_run0 := by decide +kernel

private def box6980_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run0.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130))).map Grid.toRows)
private def box6980_6_gram43_run8 : Option (Grid 12) := box6980_6_gram43_run8Rows.map Grid.ofRows
private theorem box6980_6_gram43_run8_eq : (box6980_6_gram43_run0.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130)) = box6980_6_gram43_run8 := by decide +kernel

private def box6980_6_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run8.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a2517251))).map Grid.toRows)
private def box6980_6_gram43_run16 : Option (Grid 12) := box6980_6_gram43_run16Rows.map Grid.ofRows
private theorem box6980_6_gram43_run16_eq : (box6980_6_gram43_run8.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a2517251)) = box6980_6_gram43_run16 := by decide +kernel

private def box6980_6_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run16.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a87386737063))).map Grid.toRows)
private def box6980_6_gram43_run24 : Option (Grid 12) := box6980_6_gram43_run24Rows.map Grid.ofRows
private theorem box6980_6_gram43_run24_eq : (box6980_6_gram43_run16.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a87386737063)) = box6980_6_gram43_run24 := by decide +kernel

private def box6980_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run24.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210))).map Grid.toRows)
private def box6980_6_gram43_run32 : Option (Grid 12) := box6980_6_gram43_run32Rows.map Grid.ofRows
private theorem box6980_6_gram43_run32_eq : (box6980_6_gram43_run24.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210)) = box6980_6_gram43_run32 := by decide +kernel

private def box6980_6_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run32.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a0717251))).map Grid.toRows)
private def box6980_6_gram43_run40 : Option (Grid 12) := box6980_6_gram43_run40Rows.map Grid.ofRows
private theorem box6980_6_gram43_run40_eq : (box6980_6_gram43_run32.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a0717251)) = box6980_6_gram43_run40 := by decide +kernel

private def box6980_6_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run40.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a17486737063))).map Grid.toRows)
private def box6980_6_gram43_run48 : Option (Grid 12) := box6980_6_gram43_run48Rows.map Grid.ofRows
private theorem box6980_6_gram43_run48_eq : (box6980_6_gram43_run40.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a17486737063)) = box6980_6_gram43_run48 := by decide +kernel

private def box6980_6_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run48.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a570))).map Grid.toRows)
private def box6980_6_gram43_run56 : Option (Grid 12) := box6980_6_gram43_run56Rows.map Grid.ofRows
private theorem box6980_6_gram43_run56_eq : (box6980_6_gram43_run48.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a570)) = box6980_6_gram43_run56 := by decide +kernel

private def box6980_6_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run56.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471))).map Grid.toRows)
private def box6980_6_gram43_run64 : Option (Grid 12) := box6980_6_gram43_run64Rows.map Grid.ofRows
private theorem box6980_6_gram43_run64_eq : (box6980_6_gram43_run56.bind (run row6980Orientation.signs 8 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471)) = box6980_6_gram43_run64 := by decide +kernel

private def box6980_6_gram43_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram43_run64.bind (run row6980Orientation.signs 6 0xb165b1a4a174b5a3b4537153))).map Grid.toRows)
private def box6980_6_gram43_run72 : Option (Grid 12) := box6980_6_gram43_run72Rows.map Grid.ofRows
private theorem box6980_6_gram43_run72_eq : (box6980_6_gram43_run64.bind (run row6980Orientation.signs 6 0xb165b1a4a174b5a3b4537153)) = box6980_6_gram43_run72 := by decide +kernel

private theorem box6980_6_gram43_run : box6980_6_gram42_left.bind (run row6980Orientation.signs 78 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130a17471536153a5717251325150316521) = box6980_6_gram43_run72 :=
  run_from_eq row6980Orientation.signs 8 70 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130a17471536153a5717251325150316521 box6980_6_gram43_run0_eq (run_from_eq row6980Orientation.signs 8 62 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130 box6980_6_gram43_run8_eq (run_from_eq row6980Orientation.signs 8 54 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a2517251 box6980_6_gram43_run16_eq (run_from_eq row6980Orientation.signs 8 46 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a87386737063 box6980_6_gram43_run24_eq (run_from_eq row6980Orientation.signs 8 38 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210 box6980_6_gram43_run32_eq (run_from_eq row6980Orientation.signs 8 30 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a0717251 box6980_6_gram43_run40_eq (run_from_eq row6980Orientation.signs 8 22 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a17486737063 box6980_6_gram43_run48_eq (run_from_eq row6980Orientation.signs 8 14 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a570 box6980_6_gram43_run56_eq (run_from_eq row6980Orientation.signs 8 6 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471 box6980_6_gram43_run64_eq (box6980_6_gram43_run72_eq)))))))))

def box6980_6_gram43 : Tree 12 := .close 78 0xb165b1a4a174b5a3b45371536153a372a172b562b162b152a5715471a261a651725154316521532174a0a57021303210b286a086b365a174867370636153a872b5626032a571a271a07172513251762165217421a870827021303210a2b6b586b286b376a174a873867370636153a3726032a271a071a651a25172513251762165217421a270827042302130a17471536153a5717251325150316521
private theorem box6980_6_gram43_checked : box6980_6_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box6980_6_gram43_run (by decide +kernel)

private def box6980_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram42_right.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a17486737153615370527651725150316521))).map Grid.toRows)
private def box6980_6_gram44_run0 : Option (Grid 12) := box6980_6_gram44_run0Rows.map Grid.ofRows
private theorem box6980_6_gram44_run0_eq : (box6980_6_gram42_right.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a17486737153615370527651725150316521)) = box6980_6_gram44_run0 := by decide +kernel

private def box6980_6_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram44_run0.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a174))).map Grid.toRows)
private def box6980_6_gram44_run8 : Option (Grid 12) := box6980_6_gram44_run8Rows.map Grid.ofRows
private theorem box6980_6_gram44_run8_eq : (box6980_6_gram44_run0.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a174)) = box6980_6_gram44_run8 := by decide +kernel

private def box6980_6_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram44_run8.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a6517251))).map Grid.toRows)
private def box6980_6_gram44_run16 : Option (Grid 12) := box6980_6_gram44_run16Rows.map Grid.ofRows
private theorem box6980_6_gram44_run16_eq : (box6980_6_gram44_run8.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a6517251)) = box6980_6_gram44_run16 := by decide +kernel

private def box6980_6_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram44_run16.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365))).map Grid.toRows)
private def box6980_6_gram44_run24 : Option (Grid 12) := box6980_6_gram44_run24Rows.map Grid.ofRows
private theorem box6980_6_gram44_run24_eq : (box6980_6_gram44_run16.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365)) = box6980_6_gram44_run24 := by decide +kernel

private def box6980_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram44_run24.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a651645172515431652174215421))).map Grid.toRows)
private def box6980_6_gram44_run32 : Option (Grid 12) := box6980_6_gram44_run32Rows.map Grid.ofRows
private theorem box6980_6_gram44_run32_eq : (box6980_6_gram44_run24.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a651645172515431652174215421)) = box6980_6_gram44_run32 := by decide +kernel

private def box6980_6_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram44_run32.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432))).map Grid.toRows)
private def box6980_6_gram44_run40 : Option (Grid 12) := box6980_6_gram44_run40Rows.map Grid.ofRows
private theorem box6980_6_gram44_run40_eq : (box6980_6_gram44_run32.bind (run row6980Orientation.signs 8 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432)) = box6980_6_gram44_run40 := by decide +kernel

private def box6980_6_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram44_run40.bind (run row6980Orientation.signs 6 0xb571b561b7216521217061ba))).map Grid.toRows)
private def box6980_6_gram44_run48 : Option (Grid 12) := box6980_6_gram44_run48Rows.map Grid.ofRows
private theorem box6980_6_gram44_run48_eq : (box6980_6_gram44_run40.bind (run row6980Orientation.signs 6 0xb571b561b7216521217061ba)) = box6980_6_gram44_run48 := by decide +kernel

private theorem box6980_6_gram44_run : box6980_6_gram42_right.bind (run row6980Orientation.signs 54 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a17486737153615370527651725150316521) = box6980_6_gram44_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a17486737153615370527651725150316521 box6980_6_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 38 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a174 box6980_6_gram44_run8_eq (run_from_eq row6980Orientation.signs 8 30 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a6517251 box6980_6_gram44_run16_eq (run_from_eq row6980Orientation.signs 8 22 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365 box6980_6_gram44_run24_eq (run_from_eq row6980Orientation.signs 8 14 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a651645172515431652174215421 box6980_6_gram44_run32_eq (run_from_eq row6980Orientation.signs 8 6 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432 box6980_6_gram44_run40_eq (box6980_6_gram44_run48_eq))))))

def box6980_6_gram44 : Tree 12 := .close 54 0xb571b561b7216521217061baa1b6b586b1a4a17471536153a172b432b461a6516451725154316521742154212170423053103210a2b6b2863275b365b165867361535072b562b152a651725176216521827042702170b586b376a17486737153615370527651725150316521
private theorem box6980_6_gram44_checked : box6980_6_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box6980_6_gram44_run (by decide +kernel)

def box6980_6_gram42 : Tree 12 := .split 6 0xa571a071a174742187537153 1 5 (-22078317271000) box6980_6_gram43 box6980_6_gram44
private theorem box6980_6_gram42_checked : box6980_6_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram42_run box6980_6_gram42_left_eq box6980_6_gram42_right_eq box6980_6_gram43_checked box6980_6_gram44_checked

private def box6980_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram41_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_6_gram45_run0 : Option (Grid 12) := box6980_6_gram45_run0Rows.map Grid.ofRows
private theorem box6980_6_gram45_run0_eq : (box6980_6_gram41_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_6_gram45_run0 := by decide +kernel

private theorem box6980_6_gram45_run : box6980_6_gram41_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_6_gram45_run0 :=
  box6980_6_gram45_run0_eq

def box6980_6_gram45 : Tree 12 := .close 1 0x3150
private theorem box6980_6_gram45_checked : box6980_6_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram41_right = true :=
  Tree.checkToFrom_close_eq box6980_6_gram45_run (by decide +kernel)

def box6980_6_gram41 : Tree 12 := .split 4 0x5072743140314230 3 5 (-59259120547706) box6980_6_gram42 box6980_6_gram45
private theorem box6980_6_gram41_checked : box6980_6_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram41_run box6980_6_gram41_left_eq box6980_6_gram41_right_eq box6980_6_gram42_checked box6980_6_gram45_checked

private def box6980_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram40_right.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b062743260327251325184314231403176215321423021303210))).map Grid.toRows)
private def box6980_6_gram46_run0 : Option (Grid 12) := box6980_6_gram46_run0Rows.map Grid.ofRows
private theorem box6980_6_gram46_run0_eq : (box6980_6_gram40_right.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b062743260327251325184314231403176215321423021303210)) = box6980_6_gram46_run0 := by decide +kernel

private def box6980_6_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram46_run0.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b0627432603272513251))).map Grid.toRows)
private def box6980_6_gram46_run8 : Option (Grid 12) := box6980_6_gram46_run8Rows.map Grid.ofRows
private theorem box6980_6_gram46_run8_eq : (box6980_6_gram46_run0.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b0627432603272513251)) = box6980_6_gram46_run8 := by decide +kernel

private def box6980_6_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram46_run8.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063))).map Grid.toRows)
private def box6980_6_gram46_run16 : Option (Grid 12) := box6980_6_gram46_run16Rows.map Grid.ofRows
private theorem box6980_6_gram46_run16_eq : (box6980_6_gram46_run8.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063)) = box6980_6_gram46_run16 := by decide +kernel

private def box6980_6_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram46_run16.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b470))).map Grid.toRows)
private def box6980_6_gram46_run24 : Option (Grid 12) := box6980_6_gram46_run24Rows.map Grid.ofRows
private theorem box6980_6_gram46_run24_eq : (box6980_6_gram46_run16.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b470)) = box6980_6_gram46_run24 := by decide +kernel

private def box6980_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram46_run24.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251))).map Grid.toRows)
private def box6980_6_gram46_run32 : Option (Grid 12) := box6980_6_gram46_run32Rows.map Grid.ofRows
private theorem box6980_6_gram46_run32_eq : (box6980_6_gram46_run24.bind (run row6980Orientation.signs 8 0x6541542064ba42989285827587539543a6517251)) = box6980_6_gram46_run32 := by decide +kernel

private def box6980_6_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram46_run32.bind (run row6980Orientation.signs 2 0x65415420))).map Grid.toRows)
private def box6980_6_gram46_run40 : Option (Grid 12) := box6980_6_gram46_run40Rows.map Grid.ofRows
private theorem box6980_6_gram46_run40_eq : (box6980_6_gram46_run32.bind (run row6980Orientation.signs 2 0x65415420)) = box6980_6_gram46_run40 := by decide +kernel

private theorem box6980_6_gram46_run : box6980_6_gram40_right.bind (run row6980Orientation.signs 42 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b062743260327251325184314231403176215321423021303210) = box6980_6_gram46_run40 :=
  run_from_eq row6980Orientation.signs 8 34 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b062743260327251325184314231403176215321423021303210 box6980_6_gram46_run0_eq (run_from_eq row6980Orientation.signs 8 26 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b0627432603272513251 box6980_6_gram46_run8_eq (run_from_eq row6980Orientation.signs 8 18 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063 box6980_6_gram46_run16_eq (run_from_eq row6980Orientation.signs 8 10 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b470 box6980_6_gram46_run24_eq (run_from_eq row6980Orientation.signs 8 2 0x6541542064ba42989285827587539543a6517251 box6980_6_gram46_run32_eq (box6980_6_gram46_run40_eq)))))

def box6980_6_gram46 : Tree 12 := .close 42 0x6541542064ba42989285827587539543a6517251a541954184315431652154215321b47082702130321081759384a17454737063875371539143b062743260327251325184314231403176215321423021303210
private theorem box6980_6_gram46_checked : box6980_6_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram40_right = true :=
  Tree.checkToFrom_close_eq box6980_6_gram46_run (by decide +kernel)

def box6980_6_gram40 : Tree 12 := .split 27 0x325121303210b28681758673715353713251762182702130321070638753715372513251213032102130321060525371765132515031 3 4 (43352836386111) box6980_6_gram41 box6980_6_gram46
private theorem box6980_6_gram40_checked : box6980_6_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram39_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram40_run box6980_6_gram40_left_eq box6980_6_gram40_right_eq box6980_6_gram41_checked box6980_6_gram46_checked

private def box6980_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram39_right.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a174715272517421423021303275605272515031))).map Grid.toRows)
private def box6980_6_gram47_run0 : Option (Grid 12) := box6980_6_gram47_run0Rows.map Grid.ofRows
private theorem box6980_6_gram47_run0_eq : (box6980_6_gram39_right.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a174715272517421423021303275605272515031)) = box6980_6_gram47_run0 := by decide +kernel

private def box6980_6_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run0.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a1747152))).map Grid.toRows)
private def box6980_6_gram47_run8 : Option (Grid 12) := box6980_6_gram47_run8Rows.map Grid.ofRows
private theorem box6980_6_gram47_run8_eq : (box6980_6_gram47_run0.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a1747152)) = box6980_6_gram47_run8 := by decide +kernel

private def box6980_6_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run8.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571))).map Grid.toRows)
private def box6980_6_gram47_run16 : Option (Grid 12) := box6980_6_gram47_run16Rows.map Grid.ofRows
private theorem box6980_6_gram47_run16_eq : (box6980_6_gram47_run8.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571)) = box6980_6_gram47_run16 := by decide +kernel

private def box6980_6_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run16.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a270))).map Grid.toRows)
private def box6980_6_gram47_run24 : Option (Grid 12) := box6980_6_gram47_run24Rows.map Grid.ofRows
private theorem box6980_6_gram47_run24_eq : (box6980_6_gram47_run16.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a270)) = box6980_6_gram47_run24 := by decide +kernel

private def box6980_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run24.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b2863275706387535072))).map Grid.toRows)
private def box6980_6_gram47_run32 : Option (Grid 12) := box6980_6_gram47_run32Rows.map Grid.ofRows
private theorem box6980_6_gram47_run32_eq : (box6980_6_gram47_run24.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b2863275706387535072)) = box6980_6_gram47_run32 := by decide +kernel

private def box6980_6_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run32.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a6517251762165217421827042302130))).map Grid.toRows)
private def box6980_6_gram47_run40 : Option (Grid 12) := box6980_6_gram47_run40Rows.map Grid.ofRows
private theorem box6980_6_gram47_run40_eq : (box6980_6_gram47_run32.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a6517251762165217421827042302130)) = box6980_6_gram47_run40 := by decide +kernel

private def box6980_6_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run40.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071))).map Grid.toRows)
private def box6980_6_gram47_run48 : Option (Grid 12) := box6980_6_gram47_run48Rows.map Grid.ofRows
private theorem box6980_6_gram47_run48_eq : (box6980_6_gram47_run40.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071)) = box6980_6_gram47_run48 := by decide +kernel

private def box6980_6_gram47_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run48.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372))).map Grid.toRows)
private def box6980_6_gram47_run56 : Option (Grid 12) := box6980_6_gram47_run56Rows.map Grid.ofRows
private theorem box6980_6_gram47_run56_eq : (box6980_6_gram47_run48.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372)) = box6980_6_gram47_run56 := by decide +kernel

private def box6980_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run56.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b2868275))).map Grid.toRows)
private def box6980_6_gram47_run64 : Option (Grid 12) := box6980_6_gram47_run64Rows.map Grid.ofRows
private theorem box6980_6_gram47_run64_eq : (box6980_6_gram47_run56.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b2868275)) = box6980_6_gram47_run64 := by decide +kernel

private def box6980_6_gram47_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run64.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421))).map Grid.toRows)
private def box6980_6_gram47_run72 : Option (Grid 12) := box6980_6_gram47_run72Rows.map Grid.ofRows
private theorem box6980_6_gram47_run72_eq : (box6980_6_gram47_run64.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421)) = box6980_6_gram47_run72 := by decide +kernel

private def box6980_6_gram47_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run72.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132))).map Grid.toRows)
private def box6980_6_gram47_run80 : Option (Grid 12) := box6980_6_gram47_run80Rows.map Grid.ofRows
private theorem box6980_6_gram47_run80_eq : (box6980_6_gram47_run72.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132)) = box6980_6_gram47_run80 := by decide +kernel

private def box6980_6_gram47_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run80.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a174867370638753))).map Grid.toRows)
private def box6980_6_gram47_run88 : Option (Grid 12) := box6980_6_gram47_run88Rows.map Grid.ofRows
private theorem box6980_6_gram47_run88_eq : (box6980_6_gram47_run80.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a174867370638753)) = box6980_6_gram47_run88 := by decide +kernel

private def box6980_6_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run88.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6))).map Grid.toRows)
private def box6980_6_gram47_run96 : Option (Grid 12) := box6980_6_gram47_run96Rows.map Grid.ofRows
private theorem box6980_6_gram47_run96_eq : (box6980_6_gram47_run88.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6)) = box6980_6_gram47_run96 := by decide +kernel

private def box6980_6_gram47_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run96.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a6517251))).map Grid.toRows)
private def box6980_6_gram47_run104 : Option (Grid 12) := box6980_6_gram47_run104Rows.map Grid.ofRows
private theorem box6980_6_gram47_run104_eq : (box6980_6_gram47_run96.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a6517251)) = box6980_6_gram47_run104 := by decide +kernel

private def box6980_6_gram47_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run104.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174))).map Grid.toRows)
private def box6980_6_gram47_run112 : Option (Grid 12) := box6980_6_gram47_run112Rows.map Grid.ofRows
private theorem box6980_6_gram47_run112_eq : (box6980_6_gram47_run104.bind (run row6980Orientation.signs 8 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174)) = box6980_6_gram47_run112 := by decide +kernel

private def box6980_6_gram47_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram47_run112.bind (run row6980Orientation.signs 6 0xb1a4a172b162b470a2b6b062))).map Grid.toRows)
private def box6980_6_gram47_run120 : Option (Grid 12) := box6980_6_gram47_run120Rows.map Grid.ofRows
private theorem box6980_6_gram47_run120_eq : (box6980_6_gram47_run112.bind (run row6980Orientation.signs 6 0xb1a4a172b162b470a2b6b062)) = box6980_6_gram47_run120 := by decide +kernel

private theorem box6980_6_gram47_run : box6980_6_gram39_right.bind (run row6980Orientation.signs 126 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a174715272517421423021303275605272515031) = box6980_6_gram47_run120 :=
  run_from_eq row6980Orientation.signs 8 118 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a174715272517421423021303275605272515031 box6980_6_gram47_run0_eq (run_from_eq row6980Orientation.signs 8 110 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a1747152 box6980_6_gram47_run8_eq (run_from_eq row6980Orientation.signs 8 102 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571 box6980_6_gram47_run16_eq (run_from_eq row6980Orientation.signs 8 94 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a270 box6980_6_gram47_run24_eq (run_from_eq row6980Orientation.signs 8 86 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b2863275706387535072 box6980_6_gram47_run32_eq (run_from_eq row6980Orientation.signs 8 78 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a6517251762165217421827042302130 box6980_6_gram47_run40_eq (run_from_eq row6980Orientation.signs 8 70 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071 box6980_6_gram47_run48_eq (run_from_eq row6980Orientation.signs 8 62 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372 box6980_6_gram47_run56_eq (run_from_eq row6980Orientation.signs 8 54 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b2868275 box6980_6_gram47_run64_eq (run_from_eq row6980Orientation.signs 8 46 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421 box6980_6_gram47_run72_eq (run_from_eq row6980Orientation.signs 8 38 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132 box6980_6_gram47_run80_eq (run_from_eq row6980Orientation.signs 8 30 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a174867370638753 box6980_6_gram47_run88_eq (run_from_eq row6980Orientation.signs 8 22 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6 box6980_6_gram47_run96_eq (run_from_eq row6980Orientation.signs 8 14 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a6517251 box6980_6_gram47_run104_eq (run_from_eq row6980Orientation.signs 8 6 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174 box6980_6_gram47_run112_eq (box6980_6_gram47_run120_eq)))))))))))))))

def box6980_6_gram47 : Tree 12 := .close 126 0xb1a4a172b162b470a2b6b062b2a1a271407174a0a2b6a086b1a4a174867370637132b2a1a271a071a651725160517621652174a0a87021303210a2b6a0863275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a65172516051762165217421a8704230213053103210a2b6b28682753275a174a8738673706387536153a372a0725072715280527132a571a271a071a651725176216521742182704230213053103210a2b6b28632757063875350727152a571a651a251725176216521a27082702130531032103275b1527152a571a071725121303210b5863275a174715272517421423021303275605272515031
private theorem box6980_6_gram47_checked : box6980_6_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box6980_6_gram47_run (by decide +kernel)

def box6980_6_gram39 : Tree 12 := .split 3 0x421064314031 1 5 (-6297132446160) box6980_6_gram40 box6980_6_gram47
private theorem box6980_6_gram39_checked : box6980_6_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram38_left = true :=
  Tree.checkToFrom_split_eq box6980_6_gram39_run box6980_6_gram39_left_eq box6980_6_gram39_right_eq box6980_6_gram40_checked box6980_6_gram47_checked

private def box6980_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram38_right.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b286728532758265867354737063403176216521827021303210))).map Grid.toRows)
private def box6980_6_gram48_run0 : Option (Grid 12) := box6980_6_gram48_run0Rows.map Grid.ofRows
private theorem box6980_6_gram48_run0_eq : (box6980_6_gram38_right.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b286728532758265867354737063403176216521827021303210)) = box6980_6_gram48_run0 := by decide +kernel

private def box6980_6_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run0.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b2867285327582658673))).map Grid.toRows)
private def box6980_6_gram48_run8 : Option (Grid 12) := box6980_6_gram48_run8Rows.map Grid.ofRows
private theorem box6980_6_gram48_run8_eq : (box6980_6_gram48_run0.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b2867285327582658673)) = box6980_6_gram48_run8 := by decide +kernel

private def box6980_6_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run8.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130))).map Grid.toRows)
private def box6980_6_gram48_run16 : Option (Grid 12) := box6980_6_gram48_run16Rows.map Grid.ofRows
private theorem box6980_6_gram48_run16_eq : (box6980_6_gram48_run8.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130)) = box6980_6_gram48_run16 := by decide +kernel

private def box6980_6_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run16.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b062))).map Grid.toRows)
private def box6980_6_gram48_run24 : Option (Grid 12) := box6980_6_gram48_run24Rows.map Grid.ofRows
private theorem box6980_6_gram48_run24_eq : (box6980_6_gram48_run16.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b062)) = box6980_6_gram48_run24 := by decide +kernel

private def box6980_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run24.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374))).map Grid.toRows)
private def box6980_6_gram48_run32 : Option (Grid 12) := box6980_6_gram48_run32Rows.map Grid.ofRows
private theorem box6980_6_gram48_run32_eq : (box6980_6_gram48_run24.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374)) = box6980_6_gram48_run32 := by decide +kernel

private def box6980_6_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run32.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270))).map Grid.toRows)
private def box6980_6_gram48_run40 : Option (Grid 12) := box6980_6_gram48_run40Rows.map Grid.ofRows
private theorem box6980_6_gram48_run40_eq : (box6980_6_gram48_run32.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270)) = box6980_6_gram48_run40 := by decide +kernel

private def box6980_6_gram48_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run40.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043))).map Grid.toRows)
private def box6980_6_gram48_run48 : Option (Grid 12) := box6980_6_gram48_run48Rows.map Grid.ofRows
private theorem box6980_6_gram48_run48_eq : (box6980_6_gram48_run40.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043)) = box6980_6_gram48_run48 := by decide +kernel

private def box6980_6_gram48_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run48.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba429892858275))).map Grid.toRows)
private def box6980_6_gram48_run56 : Option (Grid 12) := box6980_6_gram48_run56Rows.map Grid.ofRows
private theorem box6980_6_gram48_run56_eq : (box6980_6_gram48_run48.bind (run row6980Orientation.signs 8 0x4052503254616451654140313240423054204320321064ba429892858275)) = box6980_6_gram48_run56 := by decide +kernel

private def box6980_6_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_6_gram48_run56.bind (run row6980Orientation.signs 7 0x4052503254616451654140313240))).map Grid.toRows)
private def box6980_6_gram48_run64 : Option (Grid 12) := box6980_6_gram48_run64Rows.map Grid.ofRows
private theorem box6980_6_gram48_run64_eq : (box6980_6_gram48_run56.bind (run row6980Orientation.signs 7 0x4052503254616451654140313240)) = box6980_6_gram48_run64 := by decide +kernel

private theorem box6980_6_gram48_run : box6980_6_gram38_right.bind (run row6980Orientation.signs 71 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b286728532758265867354737063403176216521827021303210) = box6980_6_gram48_run64 :=
  run_from_eq row6980Orientation.signs 8 63 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b286728532758265867354737063403176216521827021303210 box6980_6_gram48_run0_eq (run_from_eq row6980Orientation.signs 8 55 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b2867285327582658673 box6980_6_gram48_run8_eq (run_from_eq row6980Orientation.signs 8 47 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130 box6980_6_gram48_run16_eq (run_from_eq row6980Orientation.signs 8 39 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b062 box6980_6_gram48_run24_eq (run_from_eq row6980Orientation.signs 8 31 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374 box6980_6_gram48_run32_eq (run_from_eq row6980Orientation.signs 8 23 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270 box6980_6_gram48_run40_eq (run_from_eq row6980Orientation.signs 8 15 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043 box6980_6_gram48_run48_eq (run_from_eq row6980Orientation.signs 8 7 0x4052503254616451654140313240423054204320321064ba429892858275 box6980_6_gram48_run56_eq (box6980_6_gram48_run64_eq))))))))

def box6980_6_gram48 : Tree 12 := .close 71 0x4052503254616451654140313240423054204320321064ba42989285827532759564547387538453615351435043a65164514351843140316521b4708270643021303210728532758265a5745374a174608386735473706374535143b06243515431762165215421827042302130642042103210b286728532758265867354737063403176216521827021303210
private theorem box6980_6_gram48_checked : box6980_6_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box6980_6_gram48_run (by decide +kernel)

def box6980_6_gram38 : Tree 12 := .split 64 0x7285327582657063762165218270213032107285327582702130321072853275826570637621652182702130321072853275826570637621652182702130321053877285327582657063875376216521827021305387728532758753827032105387728582657063875376216521827021705387728582658270875372516521 3 4 (66641564686244) box6980_6_gram39 box6980_6_gram48
theorem box6980_6_gram38_checked : box6980_6_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box6980_6_gram38_run box6980_6_gram38_left_eq box6980_6_gram38_right_eq box6980_6_gram39_checked box6980_6_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
