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
private def box6980_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram32_right.bind (run row6980Orientation.signs 8 0x5387b28672858163875382705387728582758673875376538270538770638753765353878753538797858753))).map Grid.toRows)
private def box6980_15_gram74_run0 : Option (Grid 12) := box6980_15_gram74_run0Rows.map Grid.ofRows
private theorem box6980_15_gram74_run0_eq : (box6980_15_gram32_right.bind (run row6980Orientation.signs 8 0x5387b28672858163875382705387728582758673875376538270538770638753765353878753538797858753)) = box6980_15_gram74_run0 := by decide +kernel

private def box6980_15_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram74_run0.bind (run row6980Orientation.signs 8 0x5387b286728581638753827053877285827586738753765382705387))).map Grid.toRows)
private def box6980_15_gram74_run8 : Option (Grid 12) := box6980_15_gram74_run8Rows.map Grid.ofRows
private theorem box6980_15_gram74_run8_eq : (box6980_15_gram74_run0.bind (run row6980Orientation.signs 8 0x5387b286728581638753827053877285827586738753765382705387)) = box6980_15_gram74_run8 := by decide +kernel

private def box6980_15_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram74_run8.bind (run row6980Orientation.signs 6 0x5387b2867285816387538270))).map Grid.toRows)
private def box6980_15_gram74_run16 : Option (Grid 12) := box6980_15_gram74_run16Rows.map Grid.ofRows
private theorem box6980_15_gram74_run16_eq : (box6980_15_gram74_run8.bind (run row6980Orientation.signs 6 0x5387b2867285816387538270)) = box6980_15_gram74_run16 := by decide +kernel

private theorem box6980_15_gram74_run : box6980_15_gram32_right.bind (run row6980Orientation.signs 22 0x5387b28672858163875382705387728582758673875376538270538770638753765353878753538797858753) = box6980_15_gram74_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x5387b28672858163875382705387728582758673875376538270538770638753765353878753538797858753 box6980_15_gram74_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x5387b286728581638753827053877285827586738753765382705387 box6980_15_gram74_run8_eq (box6980_15_gram74_run16_eq))

private def box6980_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram74_run16 0 0 3 4 (71980063031881) false).map Grid.toRows)
private def box6980_15_gram74_left : Option (Grid 12) := box6980_15_gram74_leftRows.map Grid.ofRows
private theorem box6980_15_gram74_left_eq : splitChild? row6980Orientation.signs box6980_15_gram74_run16 0 0 3 4 (71980063031881) false = box6980_15_gram74_left := by decide +kernel

private def box6980_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram74_run16 0 0 3 4 (71980063031881) true).map Grid.toRows)
private def box6980_15_gram74_right : Option (Grid 12) := box6980_15_gram74_rightRows.map Grid.ofRows
private theorem box6980_15_gram74_right_eq : splitChild? row6980Orientation.signs box6980_15_gram74_run16 0 0 3 4 (71980063031881) true = box6980_15_gram74_right := by decide +kernel

private def box6980_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram74_left.bind (run row6980Orientation.signs 8 0x706376536153217042105387b5869286728582757183608370638753765364314031))).map Grid.toRows)
private def box6980_15_gram75_run0 : Option (Grid 12) := box6980_15_gram75_run0Rows.map Grid.ofRows
private theorem box6980_15_gram75_run0_eq : (box6980_15_gram74_left.bind (run row6980Orientation.signs 8 0x706376536153217042105387b5869286728582757183608370638753765364314031)) = box6980_15_gram75_run0 := by decide +kernel

private def box6980_15_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram75_run0.bind (run row6980Orientation.signs 8 0x706376536153217042105387b58692867285))).map Grid.toRows)
private def box6980_15_gram75_run8 : Option (Grid 12) := box6980_15_gram75_run8Rows.map Grid.ofRows
private theorem box6980_15_gram75_run8_eq : (box6980_15_gram75_run0.bind (run row6980Orientation.signs 8 0x706376536153217042105387b58692867285)) = box6980_15_gram75_run8 := by decide +kernel

private def box6980_15_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram75_run8.bind (run row6980Orientation.signs 1 0x7063))).map Grid.toRows)
private def box6980_15_gram75_run16 : Option (Grid 12) := box6980_15_gram75_run16Rows.map Grid.ofRows
private theorem box6980_15_gram75_run16_eq : (box6980_15_gram75_run8.bind (run row6980Orientation.signs 1 0x7063)) = box6980_15_gram75_run16 := by decide +kernel

private theorem box6980_15_gram75_run : box6980_15_gram74_left.bind (run row6980Orientation.signs 17 0x706376536153217042105387b5869286728582757183608370638753765364314031) = box6980_15_gram75_run16 :=
  run_from_eq row6980Orientation.signs 8 9 0x706376536153217042105387b5869286728582757183608370638753765364314031 box6980_15_gram75_run0_eq (run_from_eq row6980Orientation.signs 8 1 0x706376536153217042105387b58692867285 box6980_15_gram75_run8_eq (box6980_15_gram75_run16_eq))

private def box6980_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram75_run16 0 0 1 5 (-2960846205815) false).map Grid.toRows)
private def box6980_15_gram75_left : Option (Grid 12) := box6980_15_gram75_leftRows.map Grid.ofRows
private theorem box6980_15_gram75_left_eq : splitChild? row6980Orientation.signs box6980_15_gram75_run16 0 0 1 5 (-2960846205815) false = box6980_15_gram75_left := by decide +kernel

private def box6980_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram75_run16 0 0 1 5 (-2960846205815) true).map Grid.toRows)
private def box6980_15_gram75_right : Option (Grid 12) := box6980_15_gram75_rightRows.map Grid.ofRows
private theorem box6980_15_gram75_right_eq : splitChild? row6980Orientation.signs box6980_15_gram75_run16 0 0 1 5 (-2960846205815) true = box6980_15_gram75_right := by decide +kernel

private def box6980_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram75_left.bind (run row6980Orientation.signs 8 0xb062b2866521827072512170725121707251217081537153))).map Grid.toRows)
private def box6980_15_gram76_run0 : Option (Grid 12) := box6980_15_gram76_run0Rows.map Grid.ofRows
private theorem box6980_15_gram76_run0_eq : (box6980_15_gram75_left.bind (run row6980Orientation.signs 8 0xb062b2866521827072512170725121707251217081537153)) = box6980_15_gram76_run0 := by decide +kernel

private def box6980_15_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram76_run0.bind (run row6980Orientation.signs 4 0xb062b28665218270))).map Grid.toRows)
private def box6980_15_gram76_run8 : Option (Grid 12) := box6980_15_gram76_run8Rows.map Grid.ofRows
private theorem box6980_15_gram76_run8_eq : (box6980_15_gram76_run0.bind (run row6980Orientation.signs 4 0xb062b28665218270)) = box6980_15_gram76_run8 := by decide +kernel

private theorem box6980_15_gram76_run : box6980_15_gram75_left.bind (run row6980Orientation.signs 12 0xb062b2866521827072512170725121707251217081537153) = box6980_15_gram76_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0xb062b2866521827072512170725121707251217081537153 box6980_15_gram76_run0_eq (box6980_15_gram76_run8_eq)

private def box6980_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram76_run8 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box6980_15_gram76_left : Option (Grid 12) := box6980_15_gram76_leftRows.map Grid.ofRows
private theorem box6980_15_gram76_left_eq : splitChild? row6980Orientation.signs box6980_15_gram76_run8 0 0 3 4 (50928217492741) false = box6980_15_gram76_left := by decide +kernel

private def box6980_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram76_run8 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box6980_15_gram76_right : Option (Grid 12) := box6980_15_gram76_rightRows.map Grid.ofRows
private theorem box6980_15_gram76_right_eq : splitChild? row6980Orientation.signs box6980_15_gram76_run8 0 0 3 4 (50928217492741) true = box6980_15_gram76_right := by decide +kernel

private def box6980_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram76_left.bind (run row6980Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box6980_15_gram77_run0 : Option (Grid 12) := box6980_15_gram77_run0Rows.map Grid.ofRows
private theorem box6980_15_gram77_run0_eq : (box6980_15_gram76_left.bind (run row6980Orientation.signs 2 0x91434031)) = box6980_15_gram77_run0 := by decide +kernel

private theorem box6980_15_gram77_run : box6980_15_gram76_left.bind (run row6980Orientation.signs 2 0x91434031) = box6980_15_gram77_run0 :=
  box6980_15_gram77_run0_eq

private def box6980_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram77_run0 0 0 1 5 (-17676037869103) false).map Grid.toRows)
private def box6980_15_gram77_left : Option (Grid 12) := box6980_15_gram77_leftRows.map Grid.ofRows
private theorem box6980_15_gram77_left_eq : splitChild? row6980Orientation.signs box6980_15_gram77_run0 0 0 1 5 (-17676037869103) false = box6980_15_gram77_left := by decide +kernel

private def box6980_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram77_run0 0 0 1 5 (-17676037869103) true).map Grid.toRows)
private def box6980_15_gram77_right : Option (Grid 12) := box6980_15_gram77_rightRows.map Grid.ofRows
private theorem box6980_15_gram77_right_eq : splitChild? row6980Orientation.signs box6980_15_gram77_run0 0 0 1 5 (-17676037869103) true = box6980_15_gram77_right := by decide +kernel

private def box6980_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram77_left.bind (run row6980Orientation.signs 8 0x978021303210b286914393819071827072513251803142702170827581757153705260525031))).map Grid.toRows)
private def box6980_15_gram78_run0 : Option (Grid 12) := box6980_15_gram78_run0Rows.map Grid.ofRows
private theorem box6980_15_gram78_run0_eq : (box6980_15_gram77_left.bind (run row6980Orientation.signs 8 0x978021303210b286914393819071827072513251803142702170827581757153705260525031)) = box6980_15_gram78_run0 := by decide +kernel

private def box6980_15_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram78_run0.bind (run row6980Orientation.signs 8 0x978021303210b2869143938190718270725132518031))).map Grid.toRows)
private def box6980_15_gram78_run8 : Option (Grid 12) := box6980_15_gram78_run8Rows.map Grid.ofRows
private theorem box6980_15_gram78_run8_eq : (box6980_15_gram78_run0.bind (run row6980Orientation.signs 8 0x978021303210b2869143938190718270725132518031)) = box6980_15_gram78_run8 := by decide +kernel

private def box6980_15_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram78_run8.bind (run row6980Orientation.signs 3 0x978021303210))).map Grid.toRows)
private def box6980_15_gram78_run16 : Option (Grid 12) := box6980_15_gram78_run16Rows.map Grid.ofRows
private theorem box6980_15_gram78_run16_eq : (box6980_15_gram78_run8.bind (run row6980Orientation.signs 3 0x978021303210)) = box6980_15_gram78_run16 := by decide +kernel

private theorem box6980_15_gram78_run : box6980_15_gram77_left.bind (run row6980Orientation.signs 19 0x978021303210b286914393819071827072513251803142702170827581757153705260525031) = box6980_15_gram78_run16 :=
  run_from_eq row6980Orientation.signs 8 11 0x978021303210b286914393819071827072513251803142702170827581757153705260525031 box6980_15_gram78_run0_eq (run_from_eq row6980Orientation.signs 8 3 0x978021303210b2869143938190718270725132518031 box6980_15_gram78_run8_eq (box6980_15_gram78_run16_eq))

private def box6980_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram78_run16 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram78_left : Option (Grid 12) := box6980_15_gram78_leftRows.map Grid.ofRows
private theorem box6980_15_gram78_left_eq : splitChild? row6980Orientation.signs box6980_15_gram78_run16 0 0 3 4 (40402294723171) false = box6980_15_gram78_left := by decide +kernel

private def box6980_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram78_run16 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram78_right : Option (Grid 12) := box6980_15_gram78_rightRows.map Grid.ofRows
private theorem box6980_15_gram78_right_eq : splitChild? row6980Orientation.signs box6980_15_gram78_run16 0 0 3 4 (40402294723171) true = box6980_15_gram78_right := by decide +kernel

private def box6980_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram78_left.bind (run row6980Orientation.signs 8 0x65217421423021307251325174314031))).map Grid.toRows)
private def box6980_15_gram79_run0 : Option (Grid 12) := box6980_15_gram79_run0Rows.map Grid.ofRows
private theorem box6980_15_gram79_run0_eq : (box6980_15_gram78_left.bind (run row6980Orientation.signs 8 0x65217421423021307251325174314031)) = box6980_15_gram79_run0 := by decide +kernel

private theorem box6980_15_gram79_run : box6980_15_gram78_left.bind (run row6980Orientation.signs 8 0x65217421423021307251325174314031) = box6980_15_gram79_run0 :=
  box6980_15_gram79_run0_eq

private def box6980_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram79_run0 0 0 3 5 (-69548070365254) false).map Grid.toRows)
private def box6980_15_gram79_left : Option (Grid 12) := box6980_15_gram79_leftRows.map Grid.ofRows
private theorem box6980_15_gram79_left_eq : splitChild? row6980Orientation.signs box6980_15_gram79_run0 0 0 3 5 (-69548070365254) false = box6980_15_gram79_left := by decide +kernel

private def box6980_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram79_run0 0 0 3 5 (-69548070365254) true).map Grid.toRows)
private def box6980_15_gram79_right : Option (Grid 12) := box6980_15_gram79_rightRows.map Grid.ofRows
private theorem box6980_15_gram79_right_eq : splitChild? row6980Orientation.signs box6980_15_gram79_run0 0 0 3 5 (-69548070365254) true = box6980_15_gram79_right := by decide +kernel

private def box6980_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram79_left.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376a1748673706387537653715361535431))).map Grid.toRows)
private def box6980_15_gram80_run0 : Option (Grid 12) := box6980_15_gram80_run0Rows.map Grid.ofRows
private theorem box6980_15_gram80_run0_eq : (box6980_15_gram79_left.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376a1748673706387537653715361535431)) = box6980_15_gram80_run0 := by decide +kernel

private def box6980_15_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run0.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376))).map Grid.toRows)
private def box6980_15_gram80_run8 : Option (Grid 12) := box6980_15_gram80_run8Rows.map Grid.ofRows
private theorem box6980_15_gram80_run8_eq : (box6980_15_gram80_run0.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376)) = box6980_15_gram80_run8 := by decide +kernel

private def box6980_15_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run8.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a5717251))).map Grid.toRows)
private def box6980_15_gram80_run16 : Option (Grid 12) := box6980_15_gram80_run16Rows.map Grid.ofRows
private theorem box6980_15_gram80_run16_eq : (box6980_15_gram80_run8.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a5717251)) = box6980_15_gram80_run16 := by decide +kernel

private def box6980_15_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run16.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4))).map Grid.toRows)
private def box6980_15_gram80_run24 : Option (Grid 12) := box6980_15_gram80_run24Rows.map Grid.ofRows
private theorem box6980_15_gram80_run24_eq : (box6980_15_gram80_run16.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4)) = box6980_15_gram80_run24 := by decide +kernel

private def box6980_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run24.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451))).map Grid.toRows)
private def box6980_15_gram80_run32 : Option (Grid 12) := box6980_15_gram80_run32Rows.map Grid.ofRows
private theorem box6980_15_gram80_run32_eq : (box6980_15_gram80_run24.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451)) = box6980_15_gram80_run32 := by decide +kernel

private def box6980_15_gram80_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run32.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a65165215421))).map Grid.toRows)
private def box6980_15_gram80_run40 : Option (Grid 12) := box6980_15_gram80_run40Rows.map Grid.ofRows
private theorem box6980_15_gram80_run40_eq : (box6980_15_gram80_run32.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a65165215421)) = box6980_15_gram80_run40 := by decide +kernel

private def box6980_15_gram80_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run40.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286))).map Grid.toRows)
private def box6980_15_gram80_run48 : Option (Grid 12) := box6980_15_gram80_run48Rows.map Grid.ofRows
private theorem box6980_15_gram80_run48_eq : (box6980_15_gram80_run40.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286)) = box6980_15_gram80_run48 := by decide +kernel

private def box6980_15_gram80_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run48.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b56454634263))).map Grid.toRows)
private def box6980_15_gram80_run56 : Option (Grid 12) := box6980_15_gram80_run56Rows.map Grid.ofRows
private theorem box6980_15_gram80_run56_eq : (box6980_15_gram80_run48.bind (run row6980Orientation.signs 8 0xb194b152b432b561b261b2516130b165b194b56454634263)) = box6980_15_gram80_run56 := by decide +kernel

private def box6980_15_gram80_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram80_run56.bind (run row6980Orientation.signs 4 0xb194b152b432b561))).map Grid.toRows)
private def box6980_15_gram80_run64 : Option (Grid 12) := box6980_15_gram80_run64Rows.map Grid.ofRows
private theorem box6980_15_gram80_run64_eq : (box6980_15_gram80_run56.bind (run row6980Orientation.signs 4 0xb194b152b432b561)) = box6980_15_gram80_run64 := by decide +kernel

private theorem box6980_15_gram80_run : box6980_15_gram79_left.bind (run row6980Orientation.signs 68 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376a1748673706387537653715361535431) = box6980_15_gram80_run64 :=
  run_from_eq row6980Orientation.signs 8 60 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376a1748673706387537653715361535431 box6980_15_gram80_run0_eq (run_from_eq row6980Orientation.signs 8 52 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376 box6980_15_gram80_run8_eq (run_from_eq row6980Orientation.signs 8 44 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a5717251 box6980_15_gram80_run16_eq (run_from_eq row6980Orientation.signs 8 36 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4 box6980_15_gram80_run24_eq (run_from_eq row6980Orientation.signs 8 28 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451 box6980_15_gram80_run32_eq (run_from_eq row6980Orientation.signs 8 20 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a65165215421 box6980_15_gram80_run40_eq (run_from_eq row6980Orientation.signs 8 12 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286 box6980_15_gram80_run48_eq (run_from_eq row6980Orientation.signs 8 4 0xb194b152b432b561b261b2516130b165b194b56454634263 box6980_15_gram80_run56_eq (box6980_15_gram80_run64_eq))))))))

def box6980_15_gram80 : Tree 12 := .close 68 0xb194b152b432b561b261b2516130b165b194b564546342636153b54391436043b562b46264bab286b476b365546342636453a6516521542182702170423064ba6153a571a651b451725132516521542121704230b376b1a4a1746153b562b162b152b432a571725132516521742142702170b786b286b376a1748673706387537653715361535431
private theorem box6980_15_gram80_checked : box6980_15_gram80.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram80_run (by decide +kernel)

private def box6980_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram79_right.bind (run row6980Orientation.signs 1 0x8753))).map Grid.toRows)
private def box6980_15_gram81_run0 : Option (Grid 12) := box6980_15_gram81_run0Rows.map Grid.ofRows
private theorem box6980_15_gram81_run0_eq : (box6980_15_gram79_right.bind (run row6980Orientation.signs 1 0x8753)) = box6980_15_gram81_run0 := by decide +kernel

private theorem box6980_15_gram81_run : box6980_15_gram79_right.bind (run row6980Orientation.signs 1 0x8753) = box6980_15_gram81_run0 :=
  box6980_15_gram81_run0_eq

def box6980_15_gram81 : Tree 12 := .close 1 0x8753
private theorem box6980_15_gram81_checked : box6980_15_gram81.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram81_run (by decide +kernel)

def box6980_15_gram79 : Tree 12 := .split 8 0x65217421423021307251325174314031 3 5 (-69548070365254) box6980_15_gram80 box6980_15_gram81
private theorem box6980_15_gram79_checked : box6980_15_gram79.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram79_run box6980_15_gram79_left_eq box6980_15_gram79_right_eq box6980_15_gram80_checked box6980_15_gram81_checked

private def box6980_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram78_right.bind (run row6980Orientation.signs 8 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b0629271725132519041843142314031423021303210))).map Grid.toRows)
private def box6980_15_gram82_run0 : Option (Grid 12) := box6980_15_gram82_run0Rows.map Grid.ofRows
private theorem box6980_15_gram82_run0_eq : (box6980_15_gram78_right.bind (run row6980Orientation.signs 8 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b0629271725132519041843142314031423021303210)) = box6980_15_gram82_run0 := by decide +kernel

private def box6980_15_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram82_run0.bind (run row6980Orientation.signs 8 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b06292717251))).map Grid.toRows)
private def box6980_15_gram82_run8 : Option (Grid 12) := box6980_15_gram82_run8Rows.map Grid.ofRows
private theorem box6980_15_gram82_run8_eq : (box6980_15_gram82_run0.bind (run row6980Orientation.signs 8 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b06292717251)) = box6980_15_gram82_run8 := by decide +kernel

private def box6980_15_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram82_run8.bind (run row6980Orientation.signs 8 0x654164b996859673954397429271743154316521742154219780b470423021303210429893849084))).map Grid.toRows)
private def box6980_15_gram82_run16 : Option (Grid 12) := box6980_15_gram82_run16Rows.map Grid.ofRows
private theorem box6980_15_gram82_run16_eq : (box6980_15_gram82_run8.bind (run row6980Orientation.signs 8 0x654164b996859673954397429271743154316521742154219780b470423021303210429893849084)) = box6980_15_gram82_run16 := by decide +kernel

private def box6980_15_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram82_run16.bind (run row6980Orientation.signs 8 0x654164b99685967395439742927174315431652174215421))).map Grid.toRows)
private def box6980_15_gram82_run24 : Option (Grid 12) := box6980_15_gram82_run24Rows.map Grid.ofRows
private theorem box6980_15_gram82_run24_eq : (box6980_15_gram82_run16.bind (run row6980Orientation.signs 8 0x654164b99685967395439742927174315431652174215421)) = box6980_15_gram82_run24 := by decide +kernel

private def box6980_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram82_run24.bind (run row6980Orientation.signs 4 0x654164b996859673))).map Grid.toRows)
private def box6980_15_gram82_run32 : Option (Grid 12) := box6980_15_gram82_run32Rows.map Grid.ofRows
private theorem box6980_15_gram82_run32_eq : (box6980_15_gram82_run24.bind (run row6980Orientation.signs 4 0x654164b996859673)) = box6980_15_gram82_run32 := by decide +kernel

private theorem box6980_15_gram82_run : box6980_15_gram78_right.bind (run row6980Orientation.signs 36 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b0629271725132519041843142314031423021303210) = box6980_15_gram82_run32 :=
  run_from_eq row6980Orientation.signs 8 28 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b0629271725132519041843142314031423021303210 box6980_15_gram82_run0_eq (run_from_eq row6980Orientation.signs 8 20 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b06292717251 box6980_15_gram82_run8_eq (run_from_eq row6980Orientation.signs 8 12 0x654164b996859673954397429271743154316521742154219780b470423021303210429893849084 box6980_15_gram82_run16_eq (run_from_eq row6980Orientation.signs 8 4 0x654164b99685967395439742927174315431652174215421 box6980_15_gram82_run24_eq (box6980_15_gram82_run32_eq))))

def box6980_15_gram82 : Tree 12 := .close 36 0x654164b996859673954397429271743154316521742154219780b47042302130321042989384908474835473924391439043b0629271725132519041843142314031423021303210
private theorem box6980_15_gram82_checked : box6980_15_gram82.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram82_run (by decide +kernel)

def box6980_15_gram78 : Tree 12 := .split 19 0x978021303210b286914393819071827072513251803142702170827581757153705260525031 3 4 (40402294723171) box6980_15_gram79 box6980_15_gram82
private theorem box6980_15_gram78_checked : box6980_15_gram78.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram77_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram78_run box6980_15_gram78_left_eq box6980_15_gram78_right_eq box6980_15_gram79_checked box6980_15_gram82_checked

private def box6980_15_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram77_right.bind (run row6980Orientation.signs 8 0x32757251217050727152725121707153615371527251217053108753715350727251217053105072725121707153b162b1527052605272515031))).map Grid.toRows)
private def box6980_15_gram83_run0 : Option (Grid 12) := box6980_15_gram83_run0Rows.map Grid.ofRows
private theorem box6980_15_gram83_run0_eq : (box6980_15_gram77_right.bind (run row6980Orientation.signs 8 0x32757251217050727152725121707153615371527251217053108753715350727251217053105072725121707153b162b1527052605272515031)) = box6980_15_gram83_run0 := by decide +kernel

private def box6980_15_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram83_run0.bind (run row6980Orientation.signs 8 0x327572512170507271527251217071536153715272512170531087537153507272512170531050727251))).map Grid.toRows)
private def box6980_15_gram83_run8 : Option (Grid 12) := box6980_15_gram83_run8Rows.map Grid.ofRows
private theorem box6980_15_gram83_run8_eq : (box6980_15_gram83_run0.bind (run row6980Orientation.signs 8 0x327572512170507271527251217071536153715272512170531087537153507272512170531050727251)) = box6980_15_gram83_run8 := by decide +kernel

private def box6980_15_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram83_run8.bind (run row6980Orientation.signs 8 0x3275725121705072715272512170715361537152725121705310))).map Grid.toRows)
private def box6980_15_gram83_run16 : Option (Grid 12) := box6980_15_gram83_run16Rows.map Grid.ofRows
private theorem box6980_15_gram83_run16_eq : (box6980_15_gram83_run8.bind (run row6980Orientation.signs 8 0x3275725121705072715272512170715361537152725121705310)) = box6980_15_gram83_run16 := by decide +kernel

private def box6980_15_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram83_run16.bind (run row6980Orientation.signs 5 0x32757251217050727152))).map Grid.toRows)
private def box6980_15_gram83_run24 : Option (Grid 12) := box6980_15_gram83_run24Rows.map Grid.ofRows
private theorem box6980_15_gram83_run24_eq : (box6980_15_gram83_run16.bind (run row6980Orientation.signs 5 0x32757251217050727152)) = box6980_15_gram83_run24 := by decide +kernel

private theorem box6980_15_gram83_run : box6980_15_gram77_right.bind (run row6980Orientation.signs 29 0x32757251217050727152725121707153615371527251217053108753715350727251217053105072725121707153b162b1527052605272515031) = box6980_15_gram83_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x32757251217050727152725121707153615371527251217053108753715350727251217053105072725121707153b162b1527052605272515031 box6980_15_gram83_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x327572512170507271527251217071536153715272512170531087537153507272512170531050727251 box6980_15_gram83_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x3275725121705072715272512170715361537152725121705310 box6980_15_gram83_run16_eq (box6980_15_gram83_run24_eq)))

private def box6980_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram83_run24 0 0 3 4 (40402294723171) false).map Grid.toRows)
private def box6980_15_gram83_left : Option (Grid 12) := box6980_15_gram83_leftRows.map Grid.ofRows
private theorem box6980_15_gram83_left_eq : splitChild? row6980Orientation.signs box6980_15_gram83_run24 0 0 3 4 (40402294723171) false = box6980_15_gram83_left := by decide +kernel

private def box6980_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram83_run24 0 0 3 4 (40402294723171) true).map Grid.toRows)
private def box6980_15_gram83_right : Option (Grid 12) := box6980_15_gram83_rightRows.map Grid.ofRows
private theorem box6980_15_gram83_right_eq : splitChild? row6980Orientation.signs box6980_15_gram83_run24 0 0 3 4 (40402294723171) true = box6980_15_gram83_right := by decide +kernel

private def box6980_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram83_left.bind (run row6980Orientation.signs 8 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b562743140316521742182702170423053103210))).map Grid.toRows)
private def box6980_15_gram84_run0 : Option (Grid 12) := box6980_15_gram84_run0Rows.map Grid.ofRows
private theorem box6980_15_gram84_run0_eq : (box6980_15_gram83_left.bind (run row6980Orientation.signs 8 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b562743140316521742182702170423053103210)) = box6980_15_gram84_run0 := by decide +kernel

private def box6980_15_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram84_run0.bind (run row6980Orientation.signs 8 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b5627431))).map Grid.toRows)
private def box6980_15_gram84_run8 : Option (Grid 12) := box6980_15_gram84_run8Rows.map Grid.ofRows
private theorem box6980_15_gram84_run8_eq : (box6980_15_gram84_run0.bind (run row6980Orientation.signs 8 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b5627431)) = box6980_15_gram84_run8 := by decide +kernel

private def box6980_15_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram84_run8.bind (run row6980Orientation.signs 8 0xb432b461b351427064304230b586b286))).map Grid.toRows)
private def box6980_15_gram84_run16 : Option (Grid 12) := box6980_15_gram84_run16Rows.map Grid.ofRows
private theorem box6980_15_gram84_run16_eq : (box6980_15_gram84_run8.bind (run row6980Orientation.signs 8 0xb432b461b351427064304230b586b286)) = box6980_15_gram84_run16 := by decide +kernel

private theorem box6980_15_gram84_run : box6980_15_gram83_left.bind (run row6980Orientation.signs 24 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b562743140316521742182702170423053103210) = box6980_15_gram84_run16 :=
  run_from_eq row6980Orientation.signs 8 16 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b562743140316521742182702170423053103210 box6980_15_gram84_run0_eq (run_from_eq row6980Orientation.signs 8 8 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b5627431 box6980_15_gram84_run8_eq (box6980_15_gram84_run16_eq))

private def box6980_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram84_run16 0 0 3 5 (-70535667055208) false).map Grid.toRows)
private def box6980_15_gram84_left : Option (Grid 12) := box6980_15_gram84_leftRows.map Grid.ofRows
private theorem box6980_15_gram84_left_eq : splitChild? row6980Orientation.signs box6980_15_gram84_run16 0 0 3 5 (-70535667055208) false = box6980_15_gram84_left := by decide +kernel

private def box6980_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram84_run16 0 0 3 5 (-70535667055208) true).map Grid.toRows)
private def box6980_15_gram84_right : Option (Grid 12) := box6980_15_gram84_rightRows.map Grid.ofRows
private theorem box6980_15_gram84_right_eq : splitChild? row6980Orientation.signs box6980_15_gram84_run16 0 0 3 5 (-70535667055208) true = box6980_15_gram84_right := by decide +kernel

private def box6980_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram84_left.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a17471837063875376538153715361535431))).map Grid.toRows)
private def box6980_15_gram85_run0 : Option (Grid 12) := box6980_15_gram85_run0Rows.map Grid.ofRows
private theorem box6980_15_gram85_run0_eq : (box6980_15_gram84_left.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a17471837063875376538153715361535431)) = box6980_15_gram85_run0 := by decide +kernel

private def box6980_15_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram85_run0.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a174))).map Grid.toRows)
private def box6980_15_gram85_run8 : Option (Grid 12) := box6980_15_gram85_run8Rows.map Grid.ofRows
private theorem box6980_15_gram85_run8_eq : (box6980_15_gram85_run0.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a174)) = box6980_15_gram85_run8 := by decide +kernel

private def box6980_15_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram85_run8.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b45164517251))).map Grid.toRows)
private def box6980_15_gram85_run16 : Option (Grid 12) := box6980_15_gram85_run16Rows.map Grid.ofRows
private theorem box6980_15_gram85_run16_eq : (box6980_15_gram85_run8.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b45164517251)) = box6980_15_gram85_run16 := by decide +kernel

private def box6980_15_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram85_run16.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465))).map Grid.toRows)
private def box6980_15_gram85_run24 : Option (Grid 12) := box6980_15_gram85_run24Rows.map Grid.ofRows
private theorem box6980_15_gram85_run24_eq : (box6980_15_gram85_run16.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465)) = box6980_15_gram85_run24 := by decide +kernel

private def box6980_15_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram85_run24.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275))).map Grid.toRows)
private def box6980_15_gram85_run32 : Option (Grid 12) := box6980_15_gram85_run32Rows.map Grid.ofRows
private theorem box6980_15_gram85_run32_eq : (box6980_15_gram85_run24.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275)) = box6980_15_gram85_run32 := by decide +kernel

private def box6980_15_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram85_run32.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a651))).map Grid.toRows)
private def box6980_15_gram85_run40 : Option (Grid 12) := box6980_15_gram85_run40Rows.map Grid.ofRows
private theorem box6980_15_gram85_run40_eq : (box6980_15_gram85_run32.bind (run row6980Orientation.signs 8 0x21b6b194b243b462423064bab4763275b3654263b543b243a651)) = box6980_15_gram85_run40 := by decide +kernel

private def box6980_15_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram85_run40.bind (run row6980Orientation.signs 5 0x21b6b194b243b4624230))).map Grid.toRows)
private def box6980_15_gram85_run48 : Option (Grid 12) := box6980_15_gram85_run48Rows.map Grid.ofRows
private theorem box6980_15_gram85_run48_eq : (box6980_15_gram85_run40.bind (run row6980Orientation.signs 5 0x21b6b194b243b4624230)) = box6980_15_gram85_run48 := by decide +kernel

private theorem box6980_15_gram85_run : box6980_15_gram84_left.bind (run row6980Orientation.signs 53 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a17471837063875376538153715361535431) = box6980_15_gram85_run48 :=
  run_from_eq row6980Orientation.signs 8 45 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a17471837063875376538153715361535431 box6980_15_gram85_run0_eq (run_from_eq row6980Orientation.signs 8 37 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a174 box6980_15_gram85_run8_eq (run_from_eq row6980Orientation.signs 8 29 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b45164517251 box6980_15_gram85_run16_eq (run_from_eq row6980Orientation.signs 8 21 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465 box6980_15_gram85_run24_eq (run_from_eq row6980Orientation.signs 8 13 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275 box6980_15_gram85_run32_eq (run_from_eq row6980Orientation.signs 8 5 0x21b6b194b243b462423064bab4763275b3654263b543b243a651 box6980_15_gram85_run40_eq (box6980_15_gram85_run48_eq))))))

def box6980_15_gram85 : Tree 12 := .close 53 0x21b6b194b243b462423064bab4763275b3654263b543b243a6517251325154212170423064bab4763275b3657653b5439143b562a571a651b465b365a17474839381a571b4516451725184317431652154212170b786b376a17471837063875376538153715361535431
private theorem box6980_15_gram85_checked : box6980_15_gram85.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram84_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram85_run (by decide +kernel)

private def box6980_15_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram84_right.bind (run row6980Orientation.signs 1 0x5130))).map Grid.toRows)
private def box6980_15_gram86_run0 : Option (Grid 12) := box6980_15_gram86_run0Rows.map Grid.ofRows
private theorem box6980_15_gram86_run0_eq : (box6980_15_gram84_right.bind (run row6980Orientation.signs 1 0x5130)) = box6980_15_gram86_run0 := by decide +kernel

private theorem box6980_15_gram86_run : box6980_15_gram84_right.bind (run row6980Orientation.signs 1 0x5130) = box6980_15_gram86_run0 :=
  box6980_15_gram86_run0_eq

def box6980_15_gram86 : Tree 12 := .close 1 0x5130
private theorem box6980_15_gram86_checked : box6980_15_gram86.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram84_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram86_run (by decide +kernel)

def box6980_15_gram84 : Tree 12 := .split 24 0xb432b461b351427064304230b586b286b165b1a4a174867376536153b562743140316521742182702170423053103210 3 5 (-70535667055208) box6980_15_gram85 box6980_15_gram86
private theorem box6980_15_gram84_checked : box6980_15_gram84.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram83_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram84_run box6980_15_gram84_left_eq box6980_15_gram84_right_eq box6980_15_gram85_checked box6980_15_gram86_checked

private def box6980_15_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram83_right.bind (run row6980Orientation.signs 8 0x654164b99685b4659543b562b47093857451645195415431403165215421217042305310))).map Grid.toRows)
private def box6980_15_gram87_run0 : Option (Grid 12) := box6980_15_gram87_run0Rows.map Grid.ofRows
private theorem box6980_15_gram87_run0_eq : (box6980_15_gram83_right.bind (run row6980Orientation.signs 8 0x654164b99685b4659543b562b47093857451645195415431403165215421217042305310)) = box6980_15_gram87_run0 := by decide +kernel

private def box6980_15_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram87_run0.bind (run row6980Orientation.signs 8 0x654164b99685b4659543b562b470938574516451))).map Grid.toRows)
private def box6980_15_gram87_run8 : Option (Grid 12) := box6980_15_gram87_run8Rows.map Grid.ofRows
private theorem box6980_15_gram87_run8_eq : (box6980_15_gram87_run0.bind (run row6980Orientation.signs 8 0x654164b99685b4659543b562b470938574516451)) = box6980_15_gram87_run8 := by decide +kernel

private def box6980_15_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram87_run8.bind (run row6980Orientation.signs 2 0x654164b9))).map Grid.toRows)
private def box6980_15_gram87_run16 : Option (Grid 12) := box6980_15_gram87_run16Rows.map Grid.ofRows
private theorem box6980_15_gram87_run16_eq : (box6980_15_gram87_run8.bind (run row6980Orientation.signs 2 0x654164b9)) = box6980_15_gram87_run16 := by decide +kernel

private theorem box6980_15_gram87_run : box6980_15_gram83_right.bind (run row6980Orientation.signs 18 0x654164b99685b4659543b562b47093857451645195415431403165215421217042305310) = box6980_15_gram87_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x654164b99685b4659543b562b47093857451645195415431403165215421217042305310 box6980_15_gram87_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x654164b99685b4659543b562b470938574516451 box6980_15_gram87_run8_eq (box6980_15_gram87_run16_eq))

def box6980_15_gram87 : Tree 12 := .close 18 0x654164b99685b4659543b562b47093857451645195415431403165215421217042305310
private theorem box6980_15_gram87_checked : box6980_15_gram87.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram83_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram87_run (by decide +kernel)

def box6980_15_gram83 : Tree 12 := .split 29 0x32757251217050727152725121707153615371527251217053108753715350727251217053105072725121707153b162b1527052605272515031 3 4 (40402294723171) box6980_15_gram84 box6980_15_gram87
private theorem box6980_15_gram83_checked : box6980_15_gram83.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram77_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram83_run box6980_15_gram83_left_eq box6980_15_gram83_right_eq box6980_15_gram84_checked box6980_15_gram87_checked

def box6980_15_gram77 : Tree 12 := .split 2 0x91434031 1 5 (-17676037869103) box6980_15_gram78 box6980_15_gram83
private theorem box6980_15_gram77_checked : box6980_15_gram77.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram76_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram77_run box6980_15_gram77_left_eq box6980_15_gram77_right_eq box6980_15_gram78_checked box6980_15_gram83_checked

private def box6980_15_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram76_right.bind (run row6980Orientation.signs 8 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431b4709384748354838473547384314031))).map Grid.toRows)
private def box6980_15_gram88_run0 : Option (Grid 12) := box6980_15_gram88_run0Rows.map Grid.ofRows
private theorem box6980_15_gram88_run0_eq : (box6980_15_gram76_right.bind (run row6980Orientation.signs 8 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431b4709384748354838473547384314031)) = box6980_15_gram88_run0 := by decide +kernel

private def box6980_15_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram88_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431))).map Grid.toRows)
private def box6980_15_gram88_run8 : Option (Grid 12) := box6980_15_gram88_run8Rows.map Grid.ofRows
private theorem box6980_15_gram88_run8_eq : (box6980_15_gram88_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431)) = box6980_15_gram88_run8 := by decide +kernel

private def box6980_15_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram88_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1949174b564917264b9b598b47697859685))).map Grid.toRows)
private def box6980_15_gram88_run16 : Option (Grid 12) := box6980_15_gram88_run16Rows.map Grid.ofRows
private theorem box6980_15_gram88_run16_eq : (box6980_15_gram88_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1949174b564917264b9b598b47697859685)) = box6980_15_gram88_run16 := by decide +kernel

private def box6980_15_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram88_run16.bind (run row6980Orientation.signs 3 0x21b6b265b194))).map Grid.toRows)
private def box6980_15_gram88_run24 : Option (Grid 12) := box6980_15_gram88_run24Rows.map Grid.ofRows
private theorem box6980_15_gram88_run24_eq : (box6980_15_gram88_run16.bind (run row6980Orientation.signs 3 0x21b6b265b194)) = box6980_15_gram88_run24 := by decide +kernel

private theorem box6980_15_gram88_run : box6980_15_gram76_right.bind (run row6980Orientation.signs 27 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431b4709384748354838473547384314031) = box6980_15_gram88_run24 :=
  run_from_eq row6980Orientation.signs 8 19 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431b4709384748354838473547384314031 box6980_15_gram88_run0_eq (run_from_eq row6980Orientation.signs 8 11 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431 box6980_15_gram88_run8_eq (run_from_eq row6980Orientation.signs 8 3 0x21b6b265b1949174b564917264b9b598b47697859685 box6980_15_gram88_run16_eq (box6980_15_gram88_run24_eq)))

def box6980_15_gram88 : Tree 12 := .close 27 0x21b6b265b1949174b564917264b9b598b4769785968596736473975374539543645143515431b4709384748354838473547384314031
private theorem box6980_15_gram88_checked : box6980_15_gram88.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram76_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram88_run (by decide +kernel)

def box6980_15_gram76 : Tree 12 := .split 12 0xb062b2866521827072512170725121707251217081537153 3 4 (50928217492741) box6980_15_gram77 box6980_15_gram88
private theorem box6980_15_gram76_checked : box6980_15_gram76.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram75_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram76_run box6980_15_gram76_left_eq box6980_15_gram76_right_eq box6980_15_gram77_checked box6980_15_gram88_checked

private def box6980_15_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram75_right.bind (run row6980Orientation.signs 8 0x72517152217071527251217071838163715272512170b2868673715282702170b162725181536153b1527152))).map Grid.toRows)
private def box6980_15_gram89_run0 : Option (Grid 12) := box6980_15_gram89_run0Rows.map Grid.ofRows
private theorem box6980_15_gram89_run0_eq : (box6980_15_gram75_right.bind (run row6980Orientation.signs 8 0x72517152217071527251217071838163715272512170b2868673715282702170b162725181536153b1527152)) = box6980_15_gram89_run0 := by decide +kernel

private def box6980_15_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram89_run0.bind (run row6980Orientation.signs 8 0x72517152217071527251217071838163715272512170b28686737152))).map Grid.toRows)
private def box6980_15_gram89_run8 : Option (Grid 12) := box6980_15_gram89_run8Rows.map Grid.ofRows
private theorem box6980_15_gram89_run8_eq : (box6980_15_gram89_run0.bind (run row6980Orientation.signs 8 0x72517152217071527251217071838163715272512170b28686737152)) = box6980_15_gram89_run8 := by decide +kernel

private def box6980_15_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram89_run8.bind (run row6980Orientation.signs 6 0x725171522170715272512170))).map Grid.toRows)
private def box6980_15_gram89_run16 : Option (Grid 12) := box6980_15_gram89_run16Rows.map Grid.ofRows
private theorem box6980_15_gram89_run16_eq : (box6980_15_gram89_run8.bind (run row6980Orientation.signs 6 0x725171522170715272512170)) = box6980_15_gram89_run16 := by decide +kernel

private theorem box6980_15_gram89_run : box6980_15_gram75_right.bind (run row6980Orientation.signs 22 0x72517152217071527251217071838163715272512170b2868673715282702170b162725181536153b1527152) = box6980_15_gram89_run16 :=
  run_from_eq row6980Orientation.signs 8 14 0x72517152217071527251217071838163715272512170b2868673715282702170b162725181536153b1527152 box6980_15_gram89_run0_eq (run_from_eq row6980Orientation.signs 8 6 0x72517152217071527251217071838163715272512170b28686737152 box6980_15_gram89_run8_eq (box6980_15_gram89_run16_eq))

private def box6980_15_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram89_run16 0 0 3 4 (50928217492741) false).map Grid.toRows)
private def box6980_15_gram89_left : Option (Grid 12) := box6980_15_gram89_leftRows.map Grid.ofRows
private theorem box6980_15_gram89_left_eq : splitChild? row6980Orientation.signs box6980_15_gram89_run16 0 0 3 4 (50928217492741) false = box6980_15_gram89_left := by decide +kernel

private def box6980_15_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram89_run16 0 0 3 4 (50928217492741) true).map Grid.toRows)
private def box6980_15_gram89_right : Option (Grid 12) := box6980_15_gram89_rightRows.map Grid.ofRows
private theorem box6980_15_gram89_right_eq : splitChild? row6980Orientation.signs box6980_15_gram89_run16 0 0 3 4 (50928217492741) true = box6980_15_gram89_right := by decide +kernel

private theorem box6980_15_gram90_run : box6980_15_gram89_left.bind (run row6980Orientation.signs 0 0x0) = box6980_15_gram89_left :=
  run_from_zero row6980Orientation.signs 0 box6980_15_gram89_left

private def box6980_15_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram89_left 0 0 1 5 (11754345457473) false).map Grid.toRows)
private def box6980_15_gram90_left : Option (Grid 12) := box6980_15_gram90_leftRows.map Grid.ofRows
private theorem box6980_15_gram90_left_eq : splitChild? row6980Orientation.signs box6980_15_gram89_left 0 0 1 5 (11754345457473) false = box6980_15_gram90_left := by decide +kernel

private def box6980_15_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_15_gram89_left 0 0 1 5 (11754345457473) true).map Grid.toRows)
private def box6980_15_gram90_right : Option (Grid 12) := box6980_15_gram90_rightRows.map Grid.ofRows
private theorem box6980_15_gram90_right_eq : splitChild? row6980Orientation.signs box6980_15_gram89_left 0 0 1 5 (11754345457473) true = box6980_15_gram90_right := by decide +kernel

private def box6980_15_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram90_left.bind (run row6980Orientation.signs 8 0x1073715270525031217051305072705272515031))).map Grid.toRows)
private def box6980_15_gram91_run0 : Option (Grid 12) := box6980_15_gram91_run0Rows.map Grid.ofRows
private theorem box6980_15_gram91_run0_eq : (box6980_15_gram90_left.bind (run row6980Orientation.signs 8 0x1073715270525031217051305072705272515031)) = box6980_15_gram91_run0 := by decide +kernel

private def box6980_15_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram91_run0.bind (run row6980Orientation.signs 2 0x10737152))).map Grid.toRows)
private def box6980_15_gram91_run8 : Option (Grid 12) := box6980_15_gram91_run8Rows.map Grid.ofRows
private theorem box6980_15_gram91_run8_eq : (box6980_15_gram91_run0.bind (run row6980Orientation.signs 2 0x10737152)) = box6980_15_gram91_run8 := by decide +kernel

private theorem box6980_15_gram91_run : box6980_15_gram90_left.bind (run row6980Orientation.signs 10 0x1073715270525031217051305072705272515031) = box6980_15_gram91_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x1073715270525031217051305072705272515031 box6980_15_gram91_run0_eq (box6980_15_gram91_run8_eq)

def box6980_15_gram91 : Tree 12 := .close 10 0x1073715270525031217051305072705272515031
private theorem box6980_15_gram91_checked : box6980_15_gram91.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram90_left = true :=
  Tree.checkToFrom_close_eq box6980_15_gram91_run (by decide +kernel)

private def box6980_15_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram90_right.bind (run row6980Orientation.signs 3 0x716371526152))).map Grid.toRows)
private def box6980_15_gram92_run0 : Option (Grid 12) := box6980_15_gram92_run0Rows.map Grid.ofRows
private theorem box6980_15_gram92_run0_eq : (box6980_15_gram90_right.bind (run row6980Orientation.signs 3 0x716371526152)) = box6980_15_gram92_run0 := by decide +kernel

private theorem box6980_15_gram92_run : box6980_15_gram90_right.bind (run row6980Orientation.signs 3 0x716371526152) = box6980_15_gram92_run0 :=
  box6980_15_gram92_run0_eq

def box6980_15_gram92 : Tree 12 := .close 3 0x716371526152
private theorem box6980_15_gram92_checked : box6980_15_gram92.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram90_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram92_run (by decide +kernel)

def box6980_15_gram90 : Tree 12 := .split 0 0x0 1 5 (11754345457473) box6980_15_gram91 box6980_15_gram92
private theorem box6980_15_gram90_checked : box6980_15_gram90.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram89_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram90_run box6980_15_gram90_left_eq box6980_15_gram90_right_eq box6980_15_gram91_checked box6980_15_gram92_checked

private def box6980_15_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram89_right.bind (run row6980Orientation.signs 8 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a174748354835473b0627152b5718431403165212170))).map Grid.toRows)
private def box6980_15_gram93_run0 : Option (Grid 12) := box6980_15_gram93_run0Rows.map Grid.ofRows
private theorem box6980_15_gram93_run0_eq : (box6980_15_gram89_right.bind (run row6980Orientation.signs 8 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a174748354835473b0627152b5718431403165212170)) = box6980_15_gram93_run0 := by decide +kernel

private def box6980_15_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram93_run0.bind (run row6980Orientation.signs 8 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a17474835483))).map Grid.toRows)
private def box6980_15_gram93_run8 : Option (Grid 12) := box6980_15_gram93_run8Rows.map Grid.ofRows
private theorem box6980_15_gram93_run8_eq : (box6980_15_gram93_run0.bind (run row6980Orientation.signs 8 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a17474835483)) = box6980_15_gram93_run8 := by decide +kernel

private def box6980_15_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram93_run8.bind (run row6980Orientation.signs 8 0x54717461546164bab465a6516451763165212170a1747453a571b4517251))).map Grid.toRows)
private def box6980_15_gram93_run16 : Option (Grid 12) := box6980_15_gram93_run16Rows.map Grid.ofRows
private theorem box6980_15_gram93_run16_eq : (box6980_15_gram93_run8.bind (run row6980Orientation.signs 8 0x54717461546164bab465a6516451763165212170a1747453a571b4517251)) = box6980_15_gram93_run16 := by decide +kernel

private def box6980_15_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram93_run16.bind (run row6980Orientation.signs 7 0x54717461546164bab465a6516451))).map Grid.toRows)
private def box6980_15_gram93_run24 : Option (Grid 12) := box6980_15_gram93_run24Rows.map Grid.ofRows
private theorem box6980_15_gram93_run24_eq : (box6980_15_gram93_run16.bind (run row6980Orientation.signs 7 0x54717461546164bab465a6516451)) = box6980_15_gram93_run24 := by decide +kernel

private theorem box6980_15_gram93_run : box6980_15_gram89_right.bind (run row6980Orientation.signs 31 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a174748354835473b0627152b5718431403165212170) = box6980_15_gram93_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a174748354835473b0627152b5718431403165212170 box6980_15_gram93_run0_eq (run_from_eq row6980Orientation.signs 8 15 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a17474835483 box6980_15_gram93_run8_eq (run_from_eq row6980Orientation.signs 8 7 0x54717461546164bab465a6516451763165212170a1747453a571b4517251 box6980_15_gram93_run16_eq (box6980_15_gram93_run24_eq)))

def box6980_15_gram93 : Tree 12 := .close 31 0x54717461546164bab465a6516451763165212170a1747453a571b45172515431b4707430b165b1a4a174748354835473b0627152b5718431403165212170
private theorem box6980_15_gram93_checked : box6980_15_gram93.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram89_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram93_run (by decide +kernel)

def box6980_15_gram89 : Tree 12 := .split 22 0x72517152217071527251217071838163715272512170b2868673715282702170b162725181536153b1527152 3 4 (50928217492741) box6980_15_gram90 box6980_15_gram93
private theorem box6980_15_gram89_checked : box6980_15_gram89.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram75_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram89_run box6980_15_gram89_left_eq box6980_15_gram89_right_eq box6980_15_gram90_checked box6980_15_gram93_checked

def box6980_15_gram75 : Tree 12 := .split 17 0x706376536153217042105387b5869286728582757183608370638753765364314031 1 5 (-2960846205815) box6980_15_gram76 box6980_15_gram89
private theorem box6980_15_gram75_checked : box6980_15_gram75.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box6980_15_gram75_run box6980_15_gram75_left_eq box6980_15_gram75_right_eq box6980_15_gram76_checked box6980_15_gram89_checked

private def box6980_15_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram74_right.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063875376536153b0628431643140318270))).map Grid.toRows)
private def box6980_15_gram94_run0 : Option (Grid 12) := box6980_15_gram94_run0Rows.map Grid.ofRows
private theorem box6980_15_gram94_run0_eq : (box6980_15_gram74_right.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063875376536153b0628431643140318270)) = box6980_15_gram94_run0 := by decide +kernel

private def box6980_15_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram94_run0.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063))).map Grid.toRows)
private def box6980_15_gram94_run8 : Option (Grid 12) := box6980_15_gram94_run8Rows.map Grid.ofRows
private theorem box6980_15_gram94_run8_eq : (box6980_15_gram94_run0.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063)) = box6980_15_gram94_run8 := by decide +kernel

private def box6980_15_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram94_run8.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b470437082702170421053877285))).map Grid.toRows)
private def box6980_15_gram94_run16 : Option (Grid 12) := box6980_15_gram94_run16Rows.map Grid.ofRows
private theorem box6980_15_gram94_run16_eq : (box6980_15_gram94_run8.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b470437082702170421053877285)) = box6980_15_gram94_run16 := by decide +kernel

private def box6980_15_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram94_run16.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a674605464735473875376537453764395435043507264514351543142314031))).map Grid.toRows)
private def box6980_15_gram94_run24 : Option (Grid 12) := box6980_15_gram94_run24Rows.map Grid.ofRows
private theorem box6980_15_gram94_run24_eq : (box6980_15_gram94_run16.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a674605464735473875376537453764395435043507264514351543142314031)) = box6980_15_gram94_run24 := by decide +kernel

private def box6980_15_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram94_run24.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643))).map Grid.toRows)
private def box6980_15_gram94_run32 : Option (Grid 12) := box6980_15_gram94_run32Rows.map Grid.ofRows
private theorem box6980_15_gram94_run32_eq : (box6980_15_gram94_run24.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643)) = box6980_15_gram94_run32 := by decide +kernel

private def box6980_15_gram94_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram94_run32.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275))).map Grid.toRows)
private def box6980_15_gram94_run40 : Option (Grid 12) := box6980_15_gram94_run40Rows.map Grid.ofRows
private theorem box6980_15_gram94_run40_eq : (box6980_15_gram94_run32.bind (run row6980Orientation.signs 8 0x624064ba4297b47697859285728582754275)) = box6980_15_gram94_run40 := by decide +kernel

private def box6980_15_gram94_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_15_gram94_run40.bind (run row6980Orientation.signs 1 0x6240))).map Grid.toRows)
private def box6980_15_gram94_run48 : Option (Grid 12) := box6980_15_gram94_run48Rows.map Grid.ofRows
private theorem box6980_15_gram94_run48_eq : (box6980_15_gram94_run40.bind (run row6980Orientation.signs 1 0x6240)) = box6980_15_gram94_run48 := by decide +kernel

private theorem box6980_15_gram94_run : box6980_15_gram74_right.bind (run row6980Orientation.signs 49 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063875376536153b0628431643140318270) = box6980_15_gram94_run48 :=
  run_from_eq row6980Orientation.signs 8 41 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063875376536153b0628431643140318270 box6980_15_gram94_run0_eq (run_from_eq row6980Orientation.signs 8 33 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063 box6980_15_gram94_run8_eq (run_from_eq row6980Orientation.signs 8 25 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b470437082702170421053877285 box6980_15_gram94_run16_eq (run_from_eq row6980Orientation.signs 8 17 0x624064ba4297b47697859285728582754275a674605464735473875376537453764395435043507264514351543142314031 box6980_15_gram94_run24_eq (run_from_eq row6980Orientation.signs 8 9 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643 box6980_15_gram94_run32_eq (run_from_eq row6980Orientation.signs 8 1 0x624064ba4297b47697859285728582754275 box6980_15_gram94_run40_eq (box6980_15_gram94_run48_eq))))))

def box6980_15_gram94 : Tree 12 := .close 49 0x624064ba4297b47697859285728582754275a6746054647354738753765374537643954350435072645143515431423140316521b47043708270217042105387728582759384748354837183847354737063875376536153b0628431643140318270
private theorem box6980_15_gram94_checked : box6980_15_gram94.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box6980_15_gram94_run (by decide +kernel)

def box6980_15_gram74 : Tree 12 := .split 22 0x5387b28672858163875382705387728582758673875376538270538770638753765353878753538797858753 3 4 (71980063031881) box6980_15_gram75 box6980_15_gram94
theorem box6980_15_gram74_checked : box6980_15_gram74.checkToFrom row6980Orientation.signs (fun _ => false) box6980_15_gram32_right = true :=
  Tree.checkToFrom_split_eq box6980_15_gram74_run box6980_15_gram74_left_eq box6980_15_gram74_right_eq box6980_15_gram75_checked box6980_15_gram94_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
