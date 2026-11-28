module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box05.Bounds

/-! # Gram checks for row 6980 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram12_right.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275826570637621652182702130321072853275827072858265706387537621652182702170538772858265706387537621652182702170538787537251))).map Grid.toRows)
private def box6980_5_gram34_run0 : Option (Grid 12) := box6980_5_gram34_run0Rows.map Grid.ofRows
private theorem box6980_5_gram34_run0_eq : (box6980_5_gram12_right.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275826570637621652182702130321072853275827072858265706387537621652182702170538772858265706387537621652182702170538787537251)) = box6980_5_gram34_run0 := by decide +kernel

private def box6980_5_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_run0.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210728532758265706376216521827021303210728532758270728582657063875376216521827021705387728582657063))).map Grid.toRows)
private def box6980_5_gram34_run8 : Option (Grid 12) := box6980_5_gram34_run8Rows.map Grid.ofRows
private theorem box6980_5_gram34_run8_eq : (box6980_5_gram34_run0.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210728532758265706376216521827021303210728532758270728582657063875376216521827021705387728582657063)) = box6980_5_gram34_run8 := by decide +kernel

private def box6980_5_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_run8.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582657063762165218270213032107285327582707285826570638753))).map Grid.toRows)
private def box6980_5_gram34_run16 : Option (Grid 12) := box6980_5_gram34_run16Rows.map Grid.ofRows
private theorem box6980_5_gram34_run16_eq : (box6980_5_gram34_run8.bind (run row6980Orientation.signs 8 0x7285327582657063762165218270213032107285327582657063762165218270213032107285327582707285826570638753)) = box6980_5_gram34_run16 := by decide +kernel

private def box6980_5_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_run16.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275826570637621652182702130))).map Grid.toRows)
private def box6980_5_gram34_run24 : Option (Grid 12) := box6980_5_gram34_run24Rows.map Grid.ofRows
private theorem box6980_5_gram34_run24_eq : (box6980_5_gram34_run16.bind (run row6980Orientation.signs 8 0x72853275826570637621652182702130321072853275826570637621652182702130)) = box6980_5_gram34_run24 := by decide +kernel

private def box6980_5_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_run24.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210))).map Grid.toRows)
private def box6980_5_gram34_run32 : Option (Grid 12) := box6980_5_gram34_run32Rows.map Grid.ofRows
private theorem box6980_5_gram34_run32_eq : (box6980_5_gram34_run24.bind (run row6980Orientation.signs 8 0x728532758265706376216521827021303210)) = box6980_5_gram34_run32 := by decide +kernel

private def box6980_5_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_run32.bind (run row6980Orientation.signs 1 0x7285))).map Grid.toRows)
private def box6980_5_gram34_run40 : Option (Grid 12) := box6980_5_gram34_run40Rows.map Grid.ofRows
private theorem box6980_5_gram34_run40_eq : (box6980_5_gram34_run32.bind (run row6980Orientation.signs 1 0x7285)) = box6980_5_gram34_run40 := by decide +kernel

private theorem box6980_5_gram34_run : box6980_5_gram12_right.bind (run row6980Orientation.signs 41 0x72853275826570637621652182702130321072853275826570637621652182702130321072853275827072858265706387537621652182702170538772858265706387537621652182702170538787537251) = box6980_5_gram34_run40 :=
  run_from_eq row6980Orientation.signs 8 33 0x72853275826570637621652182702130321072853275826570637621652182702130321072853275827072858265706387537621652182702170538772858265706387537621652182702170538787537251 box6980_5_gram34_run0_eq (run_from_eq row6980Orientation.signs 8 25 0x728532758265706376216521827021303210728532758265706376216521827021303210728532758270728582657063875376216521827021705387728582657063 box6980_5_gram34_run8_eq (run_from_eq row6980Orientation.signs 8 17 0x7285327582657063762165218270213032107285327582657063762165218270213032107285327582707285826570638753 box6980_5_gram34_run16_eq (run_from_eq row6980Orientation.signs 8 9 0x72853275826570637621652182702130321072853275826570637621652182702130 box6980_5_gram34_run24_eq (run_from_eq row6980Orientation.signs 8 1 0x728532758265706376216521827021303210 box6980_5_gram34_run32_eq (box6980_5_gram34_run40_eq)))))

private def box6980_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram34_run40 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box6980_5_gram34_left : Option (Grid 12) := box6980_5_gram34_leftRows.map Grid.ofRows
private theorem box6980_5_gram34_left_eq : splitChild? row6980Orientation.signs box6980_5_gram34_run40 0 0 3 4 (65738790323292) false = box6980_5_gram34_left := by decide +kernel

private def box6980_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram34_run40 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box6980_5_gram34_right : Option (Grid 12) := box6980_5_gram34_rightRows.map Grid.ofRows
private theorem box6980_5_gram34_right_eq : splitChild? row6980Orientation.signs box6980_5_gram34_run40 0 0 3 4 (65738790323292) true = box6980_5_gram34_right := by decide +kernel

private def box6980_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_left.bind (run row6980Orientation.signs 8 0x32752130321072853275826565218270213032107285327582657063762165218270213042103210728532757063643140317621827021303210))).map Grid.toRows)
private def box6980_5_gram35_run0 : Option (Grid 12) := box6980_5_gram35_run0Rows.map Grid.ofRows
private theorem box6980_5_gram35_run0_eq : (box6980_5_gram34_left.bind (run row6980Orientation.signs 8 0x32752130321072853275826565218270213032107285327582657063762165218270213042103210728532757063643140317621827021303210)) = box6980_5_gram35_run0 := by decide +kernel

private def box6980_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram35_run0.bind (run row6980Orientation.signs 8 0x327521303210728532758265652182702130321072853275826570637621652182702130421032107285))).map Grid.toRows)
private def box6980_5_gram35_run8 : Option (Grid 12) := box6980_5_gram35_run8Rows.map Grid.ofRows
private theorem box6980_5_gram35_run8_eq : (box6980_5_gram35_run0.bind (run row6980Orientation.signs 8 0x327521303210728532758265652182702130321072853275826570637621652182702130421032107285)) = box6980_5_gram35_run8 := by decide +kernel

private def box6980_5_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram35_run8.bind (run row6980Orientation.signs 8 0x3275213032107285327582656521827021303210728532758265))).map Grid.toRows)
private def box6980_5_gram35_run16 : Option (Grid 12) := box6980_5_gram35_run16Rows.map Grid.ofRows
private theorem box6980_5_gram35_run16_eq : (box6980_5_gram35_run8.bind (run row6980Orientation.signs 8 0x3275213032107285327582656521827021303210728532758265)) = box6980_5_gram35_run16 := by decide +kernel

private def box6980_5_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram35_run16.bind (run row6980Orientation.signs 5 0x32752130321072853275))).map Grid.toRows)
private def box6980_5_gram35_run24 : Option (Grid 12) := box6980_5_gram35_run24Rows.map Grid.ofRows
private theorem box6980_5_gram35_run24_eq : (box6980_5_gram35_run16.bind (run row6980Orientation.signs 5 0x32752130321072853275)) = box6980_5_gram35_run24 := by decide +kernel

private theorem box6980_5_gram35_run : box6980_5_gram34_left.bind (run row6980Orientation.signs 29 0x32752130321072853275826565218270213032107285327582657063762165218270213042103210728532757063643140317621827021303210) = box6980_5_gram35_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x32752130321072853275826565218270213032107285327582657063762165218270213042103210728532757063643140317621827021303210 box6980_5_gram35_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x327521303210728532758265652182702130321072853275826570637621652182702130421032107285 box6980_5_gram35_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x3275213032107285327582656521827021303210728532758265 box6980_5_gram35_run16_eq (box6980_5_gram35_run24_eq)))

private def box6980_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram35_run24 0 0 1 5 (-6726837137833) false).map Grid.toRows)
private def box6980_5_gram35_left : Option (Grid 12) := box6980_5_gram35_leftRows.map Grid.ofRows
private theorem box6980_5_gram35_left_eq : splitChild? row6980Orientation.signs box6980_5_gram35_run24 0 0 1 5 (-6726837137833) false = box6980_5_gram35_left := by decide +kernel

private def box6980_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram35_run24 0 0 1 5 (-6726837137833) true).map Grid.toRows)
private def box6980_5_gram35_right : Option (Grid 12) := box6980_5_gram35_rightRows.map Grid.ofRows
private theorem box6980_5_gram35_right_eq : splitChild? row6980Orientation.signs box6980_5_gram35_run24 0 0 1 5 (-6726837137833) true = box6980_5_gram35_right := by decide +kernel

private def box6980_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram35_left.bind (run row6980Orientation.signs 8 0x8165867370638753715372513251762165215321213032107153325121303210325121306052537132515031))).map Grid.toRows)
private def box6980_5_gram36_run0 : Option (Grid 12) := box6980_5_gram36_run0Rows.map Grid.ofRows
private theorem box6980_5_gram36_run0_eq : (box6980_5_gram35_left.bind (run row6980Orientation.signs 8 0x8165867370638753715372513251762165215321213032107153325121303210325121306052537132515031)) = box6980_5_gram36_run0 := by decide +kernel

private def box6980_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram36_run0.bind (run row6980Orientation.signs 8 0x81658673706387537153725132517621652153212130321071533251))).map Grid.toRows)
private def box6980_5_gram36_run8 : Option (Grid 12) := box6980_5_gram36_run8Rows.map Grid.ofRows
private theorem box6980_5_gram36_run8_eq : (box6980_5_gram36_run0.bind (run row6980Orientation.signs 8 0x81658673706387537153725132517621652153212130321071533251)) = box6980_5_gram36_run8 := by decide +kernel

private def box6980_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram36_run8.bind (run row6980Orientation.signs 6 0x816586737063875371537251))).map Grid.toRows)
private def box6980_5_gram36_run16 : Option (Grid 12) := box6980_5_gram36_run16Rows.map Grid.ofRows
private theorem box6980_5_gram36_run16_eq : (box6980_5_gram36_run8.bind (run row6980Orientation.signs 6 0x816586737063875371537251)) = box6980_5_gram36_run16 := by decide +kernel

private theorem box6980_5_gram36_run : box6980_5_gram35_left.bind (run row6980Orientation.signs 22 0x8165867370638753715372513251762165215321213032107153325121303210325121306052537132515031) = box6980_5_gram36_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x8165867370638753715372513251762165215321213032107153325121303210325121306052537132515031 box6980_5_gram36_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x81658673706387537153725132517621652153212130321071533251 box6980_5_gram36_run8_eq (box6980_5_gram36_run16_eq))

private def box6980_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram36_run16 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box6980_5_gram36_left : Option (Grid 12) := box6980_5_gram36_leftRows.map Grid.ofRows
private theorem box6980_5_gram36_left_eq : splitChild? row6980Orientation.signs box6980_5_gram36_run16 0 0 3 4 (42361172280489) false = box6980_5_gram36_left := by decide +kernel

private def box6980_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram36_run16 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box6980_5_gram36_right : Option (Grid 12) := box6980_5_gram36_rightRows.map Grid.ofRows
private theorem box6980_5_gram36_right_eq : splitChild? row6980Orientation.signs box6980_5_gram36_run16 0 0 3 4 (42361172280489) true = box6980_5_gram36_right := by decide +kernel

private def box6980_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram36_left.bind (run row6980Orientation.signs 8 0x742142302130321050723251924174314031423021303210))).map Grid.toRows)
private def box6980_5_gram37_run0 : Option (Grid 12) := box6980_5_gram37_run0Rows.map Grid.ofRows
private theorem box6980_5_gram37_run0_eq : (box6980_5_gram36_left.bind (run row6980Orientation.signs 8 0x742142302130321050723251924174314031423021303210)) = box6980_5_gram37_run0 := by decide +kernel

private def box6980_5_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram37_run0.bind (run row6980Orientation.signs 4 0x7421423021303210))).map Grid.toRows)
private def box6980_5_gram37_run8 : Option (Grid 12) := box6980_5_gram37_run8Rows.map Grid.ofRows
private theorem box6980_5_gram37_run8_eq : (box6980_5_gram37_run0.bind (run row6980Orientation.signs 4 0x7421423021303210)) = box6980_5_gram37_run8 := by decide +kernel

private theorem box6980_5_gram37_run : box6980_5_gram36_left.bind (run row6980Orientation.signs 12 0x742142302130321050723251924174314031423021303210) = box6980_5_gram37_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x742142302130321050723251924174314031423021303210 box6980_5_gram37_run0_eq (box6980_5_gram37_run8_eq)

private def box6980_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram37_run8 0 0 3 5 (-60234428573518) false).map Grid.toRows)
private def box6980_5_gram37_left : Option (Grid 12) := box6980_5_gram37_leftRows.map Grid.ofRows
private theorem box6980_5_gram37_left_eq : splitChild? row6980Orientation.signs box6980_5_gram37_run8 0 0 3 5 (-60234428573518) false = box6980_5_gram37_left := by decide +kernel

private def box6980_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram37_run8 0 0 3 5 (-60234428573518) true).map Grid.toRows)
private def box6980_5_gram37_right : Option (Grid 12) := box6980_5_gram37_rightRows.map Grid.ofRows
private theorem box6980_5_gram37_right_eq : splitChild? row6980Orientation.signs box6980_5_gram37_run8 0 0 3 5 (-60234428573518) true = box6980_5_gram37_right := by decide +kernel

private def box6980_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram37_left.bind (run row6980Orientation.signs 8 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a17486737063875376538153715361535431))).map Grid.toRows)
private def box6980_5_gram38_run0 : Option (Grid 12) := box6980_5_gram38_run0Rows.map Grid.ofRows
private theorem box6980_5_gram38_run0_eq : (box6980_5_gram37_left.bind (run row6980Orientation.signs 8 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a17486737063875376538153715361535431)) = box6980_5_gram38_run0 := by decide +kernel

private def box6980_5_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram38_run0.bind (run row6980Orientation.signs 8 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a174))).map Grid.toRows)
private def box6980_5_gram38_run8 : Option (Grid 12) := box6980_5_gram38_run8Rows.map Grid.ofRows
private theorem box6980_5_gram38_run8_eq : (box6980_5_gram38_run0.bind (run row6980Orientation.signs 8 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a174)) = box6980_5_gram38_run8 := by decide +kernel

private def box6980_5_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram38_run8.bind (run row6980Orientation.signs 8 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143))).map Grid.toRows)
private def box6980_5_gram38_run16 : Option (Grid 12) := box6980_5_gram38_run16Rows.map Grid.ofRows
private theorem box6980_5_gram38_run16_eq : (box6980_5_gram38_run8.bind (run row6980Orientation.signs 8 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143)) = box6980_5_gram38_run16 := by decide +kernel

private def box6980_5_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram38_run16.bind (run row6980Orientation.signs 7 0xa2b69381a651b286615391439381))).map Grid.toRows)
private def box6980_5_gram38_run24 : Option (Grid 12) := box6980_5_gram38_run24Rows.map Grid.ofRows
private theorem box6980_5_gram38_run24_eq : (box6980_5_gram38_run16.bind (run row6980Orientation.signs 7 0xa2b69381a651b286615391439381)) = box6980_5_gram38_run24 := by decide +kernel

private theorem box6980_5_gram38_run : box6980_5_gram37_left.bind (run row6980Orientation.signs 31 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a17486737063875376538153715361535431) = box6980_5_gram38_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a17486737063875376538153715361535431 box6980_5_gram38_run0_eq (run_from_eq row6980Orientation.signs 8 15 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a174 box6980_5_gram38_run8_eq (run_from_eq row6980Orientation.signs 8 7 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143 box6980_5_gram38_run16_eq (box6980_5_gram38_run24_eq)))

private def box6980_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram38_run24 0 0 1 5 (-22607433221299) false).map Grid.toRows)
private def box6980_5_gram38_left : Option (Grid 12) := box6980_5_gram38_leftRows.map Grid.ofRows
private theorem box6980_5_gram38_left_eq : splitChild? row6980Orientation.signs box6980_5_gram38_run24 0 0 1 5 (-22607433221299) false = box6980_5_gram38_left := by decide +kernel

private def box6980_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_5_gram38_run24 0 0 1 5 (-22607433221299) true).map Grid.toRows)
private def box6980_5_gram38_right : Option (Grid 12) := box6980_5_gram38_rightRows.map Grid.ofRows
private theorem box6980_5_gram38_right_eq : splitChild? row6980Orientation.signs box6980_5_gram38_run24 0 0 1 5 (-22607433221299) true = box6980_5_gram38_right := by decide +kernel

private def box6980_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram38_left.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a072805270527432a571a27172513251503165215421))).map Grid.toRows)
private def box6980_5_gram39_run0 : Option (Grid 12) := box6980_5_gram39_run0Rows.map Grid.ofRows
private theorem box6980_5_gram39_run0_eq : (box6980_5_gram38_left.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a072805270527432a571a27172513251503165215421)) = box6980_5_gram39_run0 := by decide +kernel

private def box6980_5_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run0.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a07280527052))).map Grid.toRows)
private def box6980_5_gram39_run8 : Option (Grid 12) := box6980_5_gram39_run8Rows.map Grid.ofRows
private theorem box6980_5_gram39_run8_eq : (box6980_5_gram39_run0.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a07280527052)) = box6980_5_gram39_run8 := by decide +kernel

private def box6980_5_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run8.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a873))).map Grid.toRows)
private def box6980_5_gram39_run16 : Option (Grid 12) := box6980_5_gram39_run16Rows.map Grid.ofRows
private theorem box6980_5_gram39_run16_eq : (box6980_5_gram39_run8.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a873)) = box6980_5_gram39_run16 := by decide +kernel

private def box6980_5_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run16.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780))).map Grid.toRows)
private def box6980_5_gram39_run24 : Option (Grid 12) := box6980_5_gram39_run24Rows.map Grid.ofRows
private theorem box6980_5_gram39_run24_eq : (box6980_5_gram39_run16.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780)) = box6980_5_gram39_run24 := by decide +kernel

private def box6980_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run24.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651))).map Grid.toRows)
private def box6980_5_gram39_run32 : Option (Grid 12) := box6980_5_gram39_run32Rows.map Grid.ofRows
private theorem box6980_5_gram39_run32_eq : (box6980_5_gram39_run24.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651)) = box6980_5_gram39_run32 := by decide +kernel

private def box6980_5_gram39_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run32.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a1748673))).map Grid.toRows)
private def box6980_5_gram39_run40 : Option (Grid 12) := box6980_5_gram39_run40Rows.map Grid.ofRows
private theorem box6980_5_gram39_run40_eq : (box6980_5_gram39_run32.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a1748673)) = box6980_5_gram39_run40 := by decide +kernel

private def box6980_5_gram39_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run40.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0))).map Grid.toRows)
private def box6980_5_gram39_run48 : Option (Grid 12) := box6980_5_gram39_run48Rows.map Grid.ofRows
private theorem box6980_5_gram39_run48_eq : (box6980_5_gram39_run40.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0)) = box6980_5_gram39_run48 := by decide +kernel

private def box6980_5_gram39_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run48.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471))).map Grid.toRows)
private def box6980_5_gram39_run56 : Option (Grid 12) := box6980_5_gram39_run56Rows.map Grid.ofRows
private theorem box6980_5_gram39_run56_eq : (box6980_5_gram39_run48.bind (run row6980Orientation.signs 8 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471)) = box6980_5_gram39_run56 := by decide +kernel

private def box6980_5_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram39_run56.bind (run row6980Orientation.signs 4 0x21b6b1a4a174b2a3))).map Grid.toRows)
private def box6980_5_gram39_run64 : Option (Grid 12) := box6980_5_gram39_run64Rows.map Grid.ofRows
private theorem box6980_5_gram39_run64_eq : (box6980_5_gram39_run56.bind (run row6980Orientation.signs 4 0x21b6b1a4a174b2a3)) = box6980_5_gram39_run64 := by decide +kernel

private theorem box6980_5_gram39_run : box6980_5_gram38_left.bind (run row6980Orientation.signs 68 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a072805270527432a571a27172513251503165215421) = box6980_5_gram39_run64 :=
  run_from_eq row6980Orientation.signs 8 60 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a072805270527432a571a27172513251503165215421 box6980_5_gram39_run0_eq (run_from_eq row6980Orientation.signs 8 52 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a07280527052 box6980_5_gram39_run8_eq (run_from_eq row6980Orientation.signs 8 44 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a873 box6980_5_gram39_run16_eq (run_from_eq row6980Orientation.signs 8 36 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780 box6980_5_gram39_run24_eq (run_from_eq row6980Orientation.signs 8 28 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651 box6980_5_gram39_run32_eq (run_from_eq row6980Orientation.signs 8 20 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a1748673 box6980_5_gram39_run40_eq (run_from_eq row6980Orientation.signs 8 12 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0 box6980_5_gram39_run48_eq (run_from_eq row6980Orientation.signs 8 4 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471 box6980_5_gram39_run56_eq (box6980_5_gram39_run64_eq))))))))

def box6980_5_gram39 : Tree 12 := .close 68 0x21b6b1a4a174b2a3b163b4536153a372a172b56254325471a271a261a651725132516521532174a0213032104298a086b3768275a174867370636153a17260329271a071a6517651725132518431b7217621652174219780a8708270423021309785b1a4a174a8738153715361539543a372a072805270527432a571a27172513251503165215421
private theorem box6980_5_gram39_checked : box6980_5_gram39.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box6980_5_gram39_run (by decide +kernel)

private def box6980_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram38_right.bind (run row6980Orientation.signs 8 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b63275b1656153b562b152a65172516521))).map Grid.toRows)
private def box6980_5_gram40_run0 : Option (Grid 12) := box6980_5_gram40_run0Rows.map Grid.ofRows
private theorem box6980_5_gram40_run0_eq : (box6980_5_gram38_right.bind (run row6980Orientation.signs 8 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b63275b1656153b562b152a65172516521)) = box6980_5_gram40_run0 := by decide +kernel

private def box6980_5_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram40_run0.bind (run row6980Orientation.signs 8 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b6))).map Grid.toRows)
private def box6980_5_gram40_run8 : Option (Grid 12) := box6980_5_gram40_run8Rows.map Grid.ofRows
private theorem box6980_5_gram40_run8_eq : (box6980_5_gram40_run0.bind (run row6980Orientation.signs 8 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b6)) = box6980_5_gram40_run8 := by decide +kernel

private def box6980_5_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram40_run8.bind (run row6980Orientation.signs 5 0xb2a1a271b261a1b6b1a4))).map Grid.toRows)
private def box6980_5_gram40_run16 : Option (Grid 12) := box6980_5_gram40_run16Rows.map Grid.ofRows
private theorem box6980_5_gram40_run16_eq : (box6980_5_gram40_run8.bind (run row6980Orientation.signs 5 0xb2a1a271b261a1b6b1a4)) = box6980_5_gram40_run16 := by decide +kernel

private theorem box6980_5_gram40_run : box6980_5_gram38_right.bind (run row6980Orientation.signs 21 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b63275b1656153b562b152a65172516521) = box6980_5_gram40_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b63275b1656153b562b152a65172516521 box6980_5_gram40_run0_eq (run_from_eq row6980Orientation.signs 8 5 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b6 box6980_5_gram40_run8_eq (box6980_5_gram40_run16_eq))

def box6980_5_gram40 : Tree 12 := .close 21 0xb2a1a271b261a1b6b1a4a172b46164516521542142302130a2b63275b1656153b562b152a65172516521
private theorem box6980_5_gram40_checked : box6980_5_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram40_run (by decide +kernel)

def box6980_5_gram38 : Tree 12 := .split 31 0xa2b69381a651b286615391439381a571a071a2519041a2708270a1749143b152a571a071725165217421b586a17486737063875376538153715361535431 1 5 (-22607433221299) box6980_5_gram39 box6980_5_gram40
private theorem box6980_5_gram38_checked : box6980_5_gram38.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram37_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram38_run box6980_5_gram38_left_eq box6980_5_gram38_right_eq box6980_5_gram39_checked box6980_5_gram40_checked

private def box6980_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram37_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_5_gram41_run0 : Option (Grid 12) := box6980_5_gram41_run0Rows.map Grid.ofRows
private theorem box6980_5_gram41_run0_eq : (box6980_5_gram37_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_5_gram41_run0 := by decide +kernel

private theorem box6980_5_gram41_run : box6980_5_gram37_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_5_gram41_run0 :=
  box6980_5_gram41_run0_eq

def box6980_5_gram41 : Tree 12 := .close 1 0x3150
private theorem box6980_5_gram41_checked : box6980_5_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram41_run (by decide +kernel)

def box6980_5_gram37 : Tree 12 := .split 12 0x742142302130321050723251924174314031423021303210 3 5 (-60234428573518) box6980_5_gram38 box6980_5_gram41
private theorem box6980_5_gram37_checked : box6980_5_gram37.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram36_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram37_run box6980_5_gram37_left_eq box6980_5_gram37_right_eq box6980_5_gram38_checked box6980_5_gram41_checked

private def box6980_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram36_right.bind (run row6980Orientation.signs 8 0x43204398429892859543934295419241843154315421827042303210429882758165938486737063875361539143725132519241843140317621652153218270423021303210))).map Grid.toRows)
private def box6980_5_gram42_run0 : Option (Grid 12) := box6980_5_gram42_run0Rows.map Grid.ofRows
private theorem box6980_5_gram42_run0_eq : (box6980_5_gram36_right.bind (run row6980Orientation.signs 8 0x43204398429892859543934295419241843154315421827042303210429882758165938486737063875361539143725132519241843140317621652153218270423021303210)) = box6980_5_gram42_run0 := by decide +kernel

private def box6980_5_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram42_run0.bind (run row6980Orientation.signs 8 0x432043984298928595439342954192418431543154218270423032104298827581659384867370638753615391437251325192418431))).map Grid.toRows)
private def box6980_5_gram42_run8 : Option (Grid 12) := box6980_5_gram42_run8Rows.map Grid.ofRows
private theorem box6980_5_gram42_run8_eq : (box6980_5_gram42_run0.bind (run row6980Orientation.signs 8 0x432043984298928595439342954192418431543154218270423032104298827581659384867370638753615391437251325192418431)) = box6980_5_gram42_run8 := by decide +kernel

private def box6980_5_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram42_run8.bind (run row6980Orientation.signs 8 0x4320439842989285954393429541924184315431542182704230321042988275816593848673))).map Grid.toRows)
private def box6980_5_gram42_run16 : Option (Grid 12) := box6980_5_gram42_run16Rows.map Grid.ofRows
private theorem box6980_5_gram42_run16_eq : (box6980_5_gram42_run8.bind (run row6980Orientation.signs 8 0x4320439842989285954393429541924184315431542182704230321042988275816593848673)) = box6980_5_gram42_run16 := by decide +kernel

private def box6980_5_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram42_run16.bind (run row6980Orientation.signs 8 0x43204398429892859543934295419241843154315421))).map Grid.toRows)
private def box6980_5_gram42_run24 : Option (Grid 12) := box6980_5_gram42_run24Rows.map Grid.ofRows
private theorem box6980_5_gram42_run24_eq : (box6980_5_gram42_run16.bind (run row6980Orientation.signs 8 0x43204398429892859543934295419241843154315421)) = box6980_5_gram42_run24 := by decide +kernel

private def box6980_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram42_run24.bind (run row6980Orientation.signs 3 0x432043984298))).map Grid.toRows)
private def box6980_5_gram42_run32 : Option (Grid 12) := box6980_5_gram42_run32Rows.map Grid.ofRows
private theorem box6980_5_gram42_run32_eq : (box6980_5_gram42_run24.bind (run row6980Orientation.signs 3 0x432043984298)) = box6980_5_gram42_run32 := by decide +kernel

private theorem box6980_5_gram42_run : box6980_5_gram36_right.bind (run row6980Orientation.signs 35 0x43204398429892859543934295419241843154315421827042303210429882758165938486737063875361539143725132519241843140317621652153218270423021303210) = box6980_5_gram42_run32 :=
  run_from_eq row6980Orientation.signs 8 27 0x43204398429892859543934295419241843154315421827042303210429882758165938486737063875361539143725132519241843140317621652153218270423021303210 box6980_5_gram42_run0_eq (run_from_eq row6980Orientation.signs 8 19 0x432043984298928595439342954192418431543154218270423032104298827581659384867370638753615391437251325192418431 box6980_5_gram42_run8_eq (run_from_eq row6980Orientation.signs 8 11 0x4320439842989285954393429541924184315431542182704230321042988275816593848673 box6980_5_gram42_run16_eq (run_from_eq row6980Orientation.signs 8 3 0x43204398429892859543934295419241843154315421 box6980_5_gram42_run24_eq (box6980_5_gram42_run32_eq))))

def box6980_5_gram42 : Tree 12 := .close 35 0x43204398429892859543934295419241843154315421827042303210429882758165938486737063875361539143725132519241843140317621652153218270423021303210
private theorem box6980_5_gram42_checked : box6980_5_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram42_run (by decide +kernel)

def box6980_5_gram36 : Tree 12 := .split 22 0x8165867370638753715372513251762165215321213032107153325121303210325121306052537132515031 3 4 (42361172280489) box6980_5_gram37 box6980_5_gram42
private theorem box6980_5_gram36_checked : box6980_5_gram36.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram36_run box6980_5_gram36_left_eq box6980_5_gram36_right_eq box6980_5_gram37_checked box6980_5_gram42_checked

private def box6980_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram35_right.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210b5863275715260527251503121303210))).map Grid.toRows)
private def box6980_5_gram43_run0 : Option (Grid 12) := box6980_5_gram43_run0Rows.map Grid.ofRows
private theorem box6980_5_gram43_run0_eq : (box6980_5_gram35_right.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210b5863275715260527251503121303210)) = box6980_5_gram43_run0 := by decide +kernel

private def box6980_5_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run0.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210))).map Grid.toRows)
private def box6980_5_gram43_run8 : Option (Grid 12) := box6980_5_gram43_run8Rows.map Grid.ofRows
private theorem box6980_5_gram43_run8_eq : (box6980_5_gram43_run0.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210)) = box6980_5_gram43_run8 := by decide +kernel

private def box6980_5_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run8.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a174))).map Grid.toRows)
private def box6980_5_gram43_run16 : Option (Grid 12) := box6980_5_gram43_run16Rows.map Grid.ofRows
private theorem box6980_5_gram43_run16_eq : (box6980_5_gram43_run8.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a174)) = box6980_5_gram43_run16 := by decide +kernel

private def box6980_5_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run16.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a0717251))).map Grid.toRows)
private def box6980_5_gram43_run24 : Option (Grid 12) := box6980_5_gram43_run24Rows.map Grid.ofRows
private theorem box6980_5_gram43_run24_eq : (box6980_5_gram43_run16.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a0717251)) = box6980_5_gram43_run24 := by decide +kernel

private def box6980_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run24.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a174))).map Grid.toRows)
private def box6980_5_gram43_run32 : Option (Grid 12) := box6980_5_gram43_run32Rows.map Grid.ofRows
private theorem box6980_5_gram43_run32_eq : (box6980_5_gram43_run24.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a174)) = box6980_5_gram43_run32 := by decide +kernel

private def box6980_5_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run32.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421))).map Grid.toRows)
private def box6980_5_gram43_run40 : Option (Grid 12) := box6980_5_gram43_run40Rows.map Grid.ofRows
private theorem box6980_5_gram43_run40_eq : (box6980_5_gram43_run32.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421)) = box6980_5_gram43_run40 := by decide +kernel

private def box6980_5_gram43_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run40.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b5627152))).map Grid.toRows)
private def box6980_5_gram43_run48 : Option (Grid 12) := box6980_5_gram43_run48Rows.map Grid.ofRows
private theorem box6980_5_gram43_run48_eq : (box6980_5_gram43_run40.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b5627152)) = box6980_5_gram43_run48 := by decide +kernel

private def box6980_5_gram43_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run48.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275))).map Grid.toRows)
private def box6980_5_gram43_run56 : Option (Grid 12) := box6980_5_gram43_run56Rows.map Grid.ofRows
private theorem box6980_5_gram43_run56_eq : (box6980_5_gram43_run48.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275)) = box6980_5_gram43_run56 := by decide +kernel

private def box6980_5_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run56.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a651725160517621652174218270))).map Grid.toRows)
private def box6980_5_gram43_run64 : Option (Grid 12) := box6980_5_gram43_run64Rows.map Grid.ofRows
private theorem box6980_5_gram43_run64_eq : (box6980_5_gram43_run56.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a651725160517621652174218270)) = box6980_5_gram43_run64 := by decide +kernel

private def box6980_5_gram43_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run64.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271))).map Grid.toRows)
private def box6980_5_gram43_run72 : Option (Grid 12) := box6980_5_gram43_run72Rows.map Grid.ofRows
private theorem box6980_5_gram43_run72_eq : (box6980_5_gram43_run64.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271)) = box6980_5_gram43_run72 := by decide +kernel

private def box6980_5_gram43_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run72.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372))).map Grid.toRows)
private def box6980_5_gram43_run80 : Option (Grid 12) := box6980_5_gram43_run80Rows.map Grid.ofRows
private theorem box6980_5_gram43_run80_eq : (box6980_5_gram43_run72.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372)) = box6980_5_gram43_run80 := by decide +kernel

private def box6980_5_gram43_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run80.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4))).map Grid.toRows)
private def box6980_5_gram43_run88 : Option (Grid 12) := box6980_5_gram43_run88Rows.map Grid.ofRows
private theorem box6980_5_gram43_run88_eq : (box6980_5_gram43_run80.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4)) = box6980_5_gram43_run88 := by decide +kernel

private def box6980_5_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run88.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a8702130))).map Grid.toRows)
private def box6980_5_gram43_run96 : Option (Grid 12) := box6980_5_gram43_run96Rows.map Grid.ofRows
private theorem box6980_5_gram43_run96_eq : (box6980_5_gram43_run88.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a8702130)) = box6980_5_gram43_run96 := by decide +kernel

private def box6980_5_gram43_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run96.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071))).map Grid.toRows)
private def box6980_5_gram43_run104 : Option (Grid 12) := box6980_5_gram43_run104Rows.map Grid.ofRows
private theorem box6980_5_gram43_run104_eq : (box6980_5_gram43_run96.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071)) = box6980_5_gram43_run104 := by decide +kernel

private def box6980_5_gram43_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run104.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572))).map Grid.toRows)
private def box6980_5_gram43_run112 : Option (Grid 12) := box6980_5_gram43_run112Rows.map Grid.ofRows
private theorem box6980_5_gram43_run112_eq : (box6980_5_gram43_run104.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572)) = box6980_5_gram43_run112 := by decide +kernel

private def box6980_5_gram43_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run112.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a086))).map Grid.toRows)
private def box6980_5_gram43_run120 : Option (Grid 12) := box6980_5_gram43_run120Rows.map Grid.ofRows
private theorem box6980_5_gram43_run120_eq : (box6980_5_gram43_run112.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a086)) = box6980_5_gram43_run120 := by decide +kernel

private def box6980_5_gram43_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run120.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b721))).map Grid.toRows)
private def box6980_5_gram43_run128 : Option (Grid 12) := box6980_5_gram43_run128Rows.map Grid.ofRows
private theorem box6980_5_gram43_run128_eq : (box6980_5_gram43_run120.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b721)) = box6980_5_gram43_run128 := by decide +kernel

private def box6980_5_gram43_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run128.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1))).map Grid.toRows)
private def box6980_5_gram43_run136 : Option (Grid 12) := box6980_5_gram43_run136Rows.map Grid.ofRows
private theorem box6980_5_gram43_run136_eq : (box6980_5_gram43_run128.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1)) = box6980_5_gram43_run136 := by decide +kernel

private def box6980_5_gram43_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run136.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a1748673))).map Grid.toRows)
private def box6980_5_gram43_run144 : Option (Grid 12) := box6980_5_gram43_run144Rows.map Grid.ofRows
private theorem box6980_5_gram43_run144_eq : (box6980_5_gram43_run136.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a1748673)) = box6980_5_gram43_run144 := by decide +kernel

private def box6980_5_gram43_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run144.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b4702130))).map Grid.toRows)
private def box6980_5_gram43_run152 : Option (Grid 12) := box6980_5_gram43_run152Rows.map Grid.ofRows
private theorem box6980_5_gram43_run152_eq : (box6980_5_gram43_run144.bind (run row6980Orientation.signs 8 0x74b274b1b7a1b471b27142717251b741b7a074a0b4702130)) = box6980_5_gram43_run152 := by decide +kernel

private def box6980_5_gram43_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram43_run152.bind (run row6980Orientation.signs 4 0x74b274b1b7a1b471))).map Grid.toRows)
private def box6980_5_gram43_run160 : Option (Grid 12) := box6980_5_gram43_run160Rows.map Grid.ofRows
private theorem box6980_5_gram43_run160_eq : (box6980_5_gram43_run152.bind (run row6980Orientation.signs 4 0x74b274b1b7a1b471)) = box6980_5_gram43_run160 := by decide +kernel

private theorem box6980_5_gram43_run : box6980_5_gram35_right.bind (run row6980Orientation.signs 164 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210b5863275715260527251503121303210) = box6980_5_gram43_run160 :=
  run_from_eq row6980Orientation.signs 8 156 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210b5863275715260527251503121303210 box6980_5_gram43_run0_eq (run_from_eq row6980Orientation.signs 8 148 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210 box6980_5_gram43_run8_eq (run_from_eq row6980Orientation.signs 8 140 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a174 box6980_5_gram43_run16_eq (run_from_eq row6980Orientation.signs 8 132 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a0717251 box6980_5_gram43_run24_eq (run_from_eq row6980Orientation.signs 8 124 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a174 box6980_5_gram43_run32_eq (run_from_eq row6980Orientation.signs 8 116 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421 box6980_5_gram43_run40_eq (run_from_eq row6980Orientation.signs 8 108 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b5627152 box6980_5_gram43_run48_eq (run_from_eq row6980Orientation.signs 8 100 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275 box6980_5_gram43_run56_eq (run_from_eq row6980Orientation.signs 8 92 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a651725160517621652174218270 box6980_5_gram43_run64_eq (run_from_eq row6980Orientation.signs 8 84 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271 box6980_5_gram43_run72_eq (run_from_eq row6980Orientation.signs 8 76 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372 box6980_5_gram43_run80_eq (run_from_eq row6980Orientation.signs 8 68 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4 box6980_5_gram43_run88_eq (run_from_eq row6980Orientation.signs 8 60 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a8702130 box6980_5_gram43_run96_eq (run_from_eq row6980Orientation.signs 8 52 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071 box6980_5_gram43_run104_eq (run_from_eq row6980Orientation.signs 8 44 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572 box6980_5_gram43_run112_eq (run_from_eq row6980Orientation.signs 8 36 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a086 box6980_5_gram43_run120_eq (run_from_eq row6980Orientation.signs 8 28 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b721 box6980_5_gram43_run128_eq (run_from_eq row6980Orientation.signs 8 20 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1 box6980_5_gram43_run136_eq (run_from_eq row6980Orientation.signs 8 12 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a1748673 box6980_5_gram43_run144_eq (run_from_eq row6980Orientation.signs 8 4 0x74b274b1b7a1b471b27142717251b741b7a074a0b4702130 box6980_5_gram43_run152_eq (box6980_5_gram43_run160_eq))))))))))))))))))))

def box6980_5_gram43 : Tree 12 := .close 164 0x74b274b1b7a1b471b27142717251b741b7a074a0b470213042a7a2b6b7a6a0863275b1a4a17486737063a172b162b062715261527132b2a1a2713271a0714071a65172516051b7217621652174a0a87021303210a2b6a0863275b1a4a1748673617370638753a572a1725072715261527132b2a1a271a071a651725160517621652174a0a870213053103210a2b6b286a0863275b165b1a4a174a8738673706387536153a572a372a172a07250727152615280527132a271a071a6517251605176216521742182704230213053103210a2b6b28682753275a17486737063875361535072b562715261527132a571a6517251762165217421a270827042302130531032103275a17470638753615350727152a571a07172517621742142302130531032103275a1745072b152715272517421423021303210b5863275715260527251503121303210
private theorem box6980_5_gram43_checked : box6980_5_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram43_run (by decide +kernel)

def box6980_5_gram35 : Tree 12 := .split 29 0x32752130321072853275826565218270213032107285327582657063762165218270213042103210728532757063643140317621827021303210 1 5 (-6726837137833) box6980_5_gram36 box6980_5_gram43
private theorem box6980_5_gram35_checked : box6980_5_gram35.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box6980_5_gram35_run box6980_5_gram35_left_eq box6980_5_gram35_right_eq box6980_5_gram36_checked box6980_5_gram43_checked

private def box6980_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram34_right.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b28672853275826586735473403176216521827021303210))).map Grid.toRows)
private def box6980_5_gram44_run0 : Option (Grid 12) := box6980_5_gram44_run0Rows.map Grid.ofRows
private theorem box6980_5_gram44_run0_eq : (box6980_5_gram34_right.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b28672853275826586735473403176216521827021303210)) = box6980_5_gram44_run0 := by decide +kernel

private def box6980_5_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram44_run0.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b286728532758265))).map Grid.toRows)
private def box6980_5_gram44_run8 : Option (Grid 12) := box6980_5_gram44_run8Rows.map Grid.ofRows
private theorem box6980_5_gram44_run8_eq : (box6980_5_gram44_run0.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b286728532758265)) = box6980_5_gram44_run8 := by decide +kernel

private def box6980_5_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram44_run8.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b06243515431762154214230))).map Grid.toRows)
private def box6980_5_gram44_run16 : Option (Grid 12) := box6980_5_gram44_run16Rows.map Grid.ofRows
private theorem box6980_5_gram44_run16_eq : (box6980_5_gram44_run8.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b06243515431762154214230)) = box6980_5_gram44_run16 := by decide +kernel

private def box6980_5_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram44_run16.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a1745473))).map Grid.toRows)
private def box6980_5_gram44_run24 : Option (Grid 12) := box6980_5_gram44_run24Rows.map Grid.ofRows
private theorem box6980_5_gram44_run24_eq : (box6980_5_gram44_run16.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a1745473)) = box6980_5_gram44_run24 := by decide +kernel

private def box6980_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram44_run24.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521))).map Grid.toRows)
private def box6980_5_gram44_run32 : Option (Grid 12) := box6980_5_gram44_run32Rows.map Grid.ofRows
private theorem box6980_5_gram44_run32_eq : (box6980_5_gram44_run24.bind (run row6980Orientation.signs 8 0x9364965493545473546164514351654164ba54735143a65143516521)) = box6980_5_gram44_run32 := by decide +kernel

private def box6980_5_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_5_gram44_run32.bind (run row6980Orientation.signs 6 0x936496549354547354616451))).map Grid.toRows)
private def box6980_5_gram44_run40 : Option (Grid 12) := box6980_5_gram44_run40Rows.map Grid.ofRows
private theorem box6980_5_gram44_run40_eq : (box6980_5_gram44_run32.bind (run row6980Orientation.signs 6 0x936496549354547354616451)) = box6980_5_gram44_run40 := by decide +kernel

private theorem box6980_5_gram44_run : box6980_5_gram34_right.bind (run row6980Orientation.signs 46 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b28672853275826586735473403176216521827021303210) = box6980_5_gram44_run40 :=
  run_from_eq row6980Orientation.signs 8 38 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b28672853275826586735473403176216521827021303210 box6980_5_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 30 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b286728532758265 box6980_5_gram44_run8_eq (run_from_eq row6980Orientation.signs 8 22 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b06243515431762154214230 box6980_5_gram44_run16_eq (run_from_eq row6980Orientation.signs 8 14 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a1745473 box6980_5_gram44_run24_eq (run_from_eq row6980Orientation.signs 8 6 0x9364965493545473546164514351654164ba54735143a65143516521 box6980_5_gram44_run32_eq (box6980_5_gram44_run40_eq)))))

def box6980_5_gram44 : Tree 12 := .close 46 0x9364965493545473546164514351654164ba54735143a65143516521b470213032103275a5745374a174547370637453b062435154317621542142302130642042103210b28672853275826586735473403176216521827021303210
private theorem box6980_5_gram44_checked : box6980_5_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box6980_5_gram44_run (by decide +kernel)

def box6980_5_gram34 : Tree 12 := .split 41 0x72853275826570637621652182702130321072853275826570637621652182702130321072853275827072858265706387537621652182702170538772858265706387537621652182702170538787537251 3 4 (65738790323292) box6980_5_gram35 box6980_5_gram44
theorem box6980_5_gram34_checked : box6980_5_gram34.checkToFrom row6980Orientation.signs (fun _ => false) box6980_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box6980_5_gram34_run box6980_5_gram34_left_eq box6980_5_gram34_right_eq box6980_5_gram35_checked box6980_5_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
