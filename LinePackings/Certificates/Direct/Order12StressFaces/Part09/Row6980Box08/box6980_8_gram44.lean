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
private def box6980_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram12_right.bind (run row6980Orientation.signs 8 0x728570637621827021707285826565218270728582707285826587538270538770638753))).map Grid.toRows)
private def box6980_8_gram44_run0 : Option (Grid 12) := box6980_8_gram44_run0Rows.map Grid.ofRows
private theorem box6980_8_gram44_run0_eq : (box6980_8_gram12_right.bind (run row6980Orientation.signs 8 0x728570637621827021707285826565218270728582707285826587538270538770638753)) = box6980_8_gram44_run0 := by decide +kernel

private def box6980_8_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram44_run0.bind (run row6980Orientation.signs 8 0x7285706376218270217072858265652182707285))).map Grid.toRows)
private def box6980_8_gram44_run8 : Option (Grid 12) := box6980_8_gram44_run8Rows.map Grid.ofRows
private theorem box6980_8_gram44_run8_eq : (box6980_8_gram44_run0.bind (run row6980Orientation.signs 8 0x7285706376218270217072858265652182707285)) = box6980_8_gram44_run8 := by decide +kernel

private def box6980_8_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram44_run8.bind (run row6980Orientation.signs 2 0x72857063))).map Grid.toRows)
private def box6980_8_gram44_run16 : Option (Grid 12) := box6980_8_gram44_run16Rows.map Grid.ofRows
private theorem box6980_8_gram44_run16_eq : (box6980_8_gram44_run8.bind (run row6980Orientation.signs 2 0x72857063)) = box6980_8_gram44_run16 := by decide +kernel

private theorem box6980_8_gram44_run : box6980_8_gram12_right.bind (run row6980Orientation.signs 18 0x728570637621827021707285826565218270728582707285826587538270538770638753) = box6980_8_gram44_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x728570637621827021707285826565218270728582707285826587538270538770638753 box6980_8_gram44_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x7285706376218270217072858265652182707285 box6980_8_gram44_run8_eq (box6980_8_gram44_run16_eq))

private def box6980_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram44_run16 0 0 3 4 (67859373693954) false).map Grid.toRows)
private def box6980_8_gram44_left : Option (Grid 12) := box6980_8_gram44_leftRows.map Grid.ofRows
private theorem box6980_8_gram44_left_eq : splitChild? row6980Orientation.signs box6980_8_gram44_run16 0 0 3 4 (67859373693954) false = box6980_8_gram44_left := by decide +kernel

private def box6980_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram44_run16 0 0 3 4 (67859373693954) true).map Grid.toRows)
private def box6980_8_gram44_right : Option (Grid 12) := box6980_8_gram44_rightRows.map Grid.ofRows
private theorem box6980_8_gram44_right_eq : splitChild? row6980Orientation.signs box6980_8_gram44_run16 0 0 3 4 (67859373693954) true = box6980_8_gram44_right := by decide +kernel

private def box6980_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram44_left.bind (run row6980Orientation.signs 8 0x217072858265706376216521827021704210728582657063643140317621652182702170))).map Grid.toRows)
private def box6980_8_gram45_run0 : Option (Grid 12) := box6980_8_gram45_run0Rows.map Grid.ofRows
private theorem box6980_8_gram45_run0_eq : (box6980_8_gram44_left.bind (run row6980Orientation.signs 8 0x217072858265706376216521827021704210728582657063643140317621652182702170)) = box6980_8_gram45_run0 := by decide +kernel

private def box6980_8_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram45_run0.bind (run row6980Orientation.signs 8 0x2170728582657063762165218270217042107285))).map Grid.toRows)
private def box6980_8_gram45_run8 : Option (Grid 12) := box6980_8_gram45_run8Rows.map Grid.ofRows
private theorem box6980_8_gram45_run8_eq : (box6980_8_gram45_run0.bind (run row6980Orientation.signs 8 0x2170728582657063762165218270217042107285)) = box6980_8_gram45_run8 := by decide +kernel

private def box6980_8_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram45_run8.bind (run row6980Orientation.signs 2 0x21707285))).map Grid.toRows)
private def box6980_8_gram45_run16 : Option (Grid 12) := box6980_8_gram45_run16Rows.map Grid.ofRows
private theorem box6980_8_gram45_run16_eq : (box6980_8_gram45_run8.bind (run row6980Orientation.signs 2 0x21707285)) = box6980_8_gram45_run16 := by decide +kernel

private theorem box6980_8_gram45_run : box6980_8_gram44_left.bind (run row6980Orientation.signs 18 0x217072858265706376216521827021704210728582657063643140317621652182702170) = box6980_8_gram45_run16 :=
  run_from_eq row6980Orientation.signs 8 10 0x217072858265706376216521827021704210728582657063643140317621652182702170 box6980_8_gram45_run0_eq (run_from_eq row6980Orientation.signs 8 2 0x2170728582657063762165218270217042107285 box6980_8_gram45_run8_eq (box6980_8_gram45_run16_eq))

private def box6980_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram45_run16 0 0 1 5 (-5461453700762) false).map Grid.toRows)
private def box6980_8_gram45_left : Option (Grid 12) := box6980_8_gram45_leftRows.map Grid.ofRows
private theorem box6980_8_gram45_left_eq : splitChild? row6980Orientation.signs box6980_8_gram45_run16 0 0 1 5 (-5461453700762) false = box6980_8_gram45_left := by decide +kernel

private def box6980_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram45_run16 0 0 1 5 (-5461453700762) true).map Grid.toRows)
private def box6980_8_gram45_right : Option (Grid 12) := box6980_8_gram45_rightRows.map Grid.ofRows
private theorem box6980_8_gram45_right_eq : splitChild? row6980Orientation.signs box6980_8_gram45_run16 0 0 1 5 (-5461453700762) true = box6980_8_gram45_right := by decide +kernel

private def box6980_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram45_left.bind (run row6980Orientation.signs 3 0x725132515031))).map Grid.toRows)
private def box6980_8_gram46_run0 : Option (Grid 12) := box6980_8_gram46_run0Rows.map Grid.ofRows
private theorem box6980_8_gram46_run0_eq : (box6980_8_gram45_left.bind (run row6980Orientation.signs 3 0x725132515031)) = box6980_8_gram46_run0 := by decide +kernel

private theorem box6980_8_gram46_run : box6980_8_gram45_left.bind (run row6980Orientation.signs 3 0x725132515031) = box6980_8_gram46_run0 :=
  box6980_8_gram46_run0_eq

private def box6980_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram46_run0 0 0 3 4 (45045204046023) false).map Grid.toRows)
private def box6980_8_gram46_left : Option (Grid 12) := box6980_8_gram46_leftRows.map Grid.ofRows
private theorem box6980_8_gram46_left_eq : splitChild? row6980Orientation.signs box6980_8_gram46_run0 0 0 3 4 (45045204046023) false = box6980_8_gram46_left := by decide +kernel

private def box6980_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram46_run0 0 0 3 4 (45045204046023) true).map Grid.toRows)
private def box6980_8_gram46_right : Option (Grid 12) := box6980_8_gram46_rightRows.map Grid.ofRows
private theorem box6980_8_gram46_right_eq : splitChild? row6980Orientation.signs box6980_8_gram46_run0 0 0 3 4 (45045204046023) true = box6980_8_gram46_right := by decide +kernel

private def box6980_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram46_left.bind (run row6980Orientation.signs 8 0x423021303210325121303210213050723251403121303210))).map Grid.toRows)
private def box6980_8_gram47_run0 : Option (Grid 12) := box6980_8_gram47_run0Rows.map Grid.ofRows
private theorem box6980_8_gram47_run0_eq : (box6980_8_gram46_left.bind (run row6980Orientation.signs 8 0x423021303210325121303210213050723251403121303210)) = box6980_8_gram47_run0 := by decide +kernel

private def box6980_8_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram47_run0.bind (run row6980Orientation.signs 4 0x4230213032103251))).map Grid.toRows)
private def box6980_8_gram47_run8 : Option (Grid 12) := box6980_8_gram47_run8Rows.map Grid.ofRows
private theorem box6980_8_gram47_run8_eq : (box6980_8_gram47_run0.bind (run row6980Orientation.signs 4 0x4230213032103251)) = box6980_8_gram47_run8 := by decide +kernel

private theorem box6980_8_gram47_run : box6980_8_gram46_left.bind (run row6980Orientation.signs 12 0x423021303210325121303210213050723251403121303210) = box6980_8_gram47_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0x423021303210325121303210213050723251403121303210 box6980_8_gram47_run0_eq (box6980_8_gram47_run8_eq)

private def box6980_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram47_run8 0 0 3 5 (-59260720192898) false).map Grid.toRows)
private def box6980_8_gram47_left : Option (Grid 12) := box6980_8_gram47_leftRows.map Grid.ofRows
private theorem box6980_8_gram47_left_eq : splitChild? row6980Orientation.signs box6980_8_gram47_run8 0 0 3 5 (-59260720192898) false = box6980_8_gram47_left := by decide +kernel

private def box6980_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram47_run8 0 0 3 5 (-59260720192898) true).map Grid.toRows)
private def box6980_8_gram47_right : Option (Grid 12) := box6980_8_gram47_rightRows.map Grid.ofRows
private theorem box6980_8_gram47_right_eq : splitChild? row6980Orientation.signs box6980_8_gram47_run8 0 0 3 5 (-59260720192898) true = box6980_8_gram47_right := by decide +kernel

private def box6980_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram47_left.bind (run row6980Orientation.signs 4 0x7421875371535431))).map Grid.toRows)
private def box6980_8_gram48_run0 : Option (Grid 12) := box6980_8_gram48_run0Rows.map Grid.ofRows
private theorem box6980_8_gram48_run0_eq : (box6980_8_gram47_left.bind (run row6980Orientation.signs 4 0x7421875371535431)) = box6980_8_gram48_run0 := by decide +kernel

private theorem box6980_8_gram48_run : box6980_8_gram47_left.bind (run row6980Orientation.signs 4 0x7421875371535431) = box6980_8_gram48_run0 :=
  box6980_8_gram48_run0_eq

private def box6980_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram48_run0 0 0 1 5 (-21033700185458) false).map Grid.toRows)
private def box6980_8_gram48_left : Option (Grid 12) := box6980_8_gram48_leftRows.map Grid.ofRows
private theorem box6980_8_gram48_left_eq : splitChild? row6980Orientation.signs box6980_8_gram48_run0 0 0 1 5 (-21033700185458) false = box6980_8_gram48_left := by decide +kernel

private def box6980_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram48_run0 0 0 1 5 (-21033700185458) true).map Grid.toRows)
private def box6980_8_gram48_right : Option (Grid 12) := box6980_8_gram48_rightRows.map Grid.ofRows
private theorem box6980_8_gram48_right_eq : splitChild? row6980Orientation.signs box6980_8_gram48_run0 0 0 1 5 (-21033700185458) true = box6980_8_gram48_right := by decide +kernel

private def box6980_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram48_left.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a07176517251325176216521742142302130a174715361536052325150316521))).map Grid.toRows)
private def box6980_8_gram49_run0 : Option (Grid 12) := box6980_8_gram49_run0Rows.map Grid.ofRows
private theorem box6980_8_gram49_run0_eq : (box6980_8_gram48_left.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a07176517251325176216521742142302130a174715361536052325150316521)) = box6980_8_gram49_run0 := by decide +kernel

private def box6980_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run0.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a0717651725132517621652174214230))).map Grid.toRows)
private def box6980_8_gram49_run8 : Option (Grid 12) := box6980_8_gram49_run8Rows.map Grid.ofRows
private theorem box6980_8_gram49_run8_eq : (box6980_8_gram49_run0.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a0717651725132517621652174214230)) = box6980_8_gram49_run8 := by decide +kernel

private def box6980_8_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run8.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571))).map Grid.toRows)
private def box6980_8_gram49_run16 : Option (Grid 12) := box6980_8_gram49_run16Rows.map Grid.ofRows
private theorem box6980_8_gram49_run16_eq : (box6980_8_gram49_run8.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571)) = box6980_8_gram49_run16 := by decide +kernel

private def box6980_8_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run16.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a27082702130))).map Grid.toRows)
private def box6980_8_gram49_run24 : Option (Grid 12) := box6980_8_gram49_run24Rows.map Grid.ofRows
private theorem box6980_8_gram49_run24_eq : (box6980_8_gram49_run16.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a27082702130)) = box6980_8_gram49_run24 := by decide +kernel

private def box6980_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run24.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153))).map Grid.toRows)
private def box6980_8_gram49_run32 : Option (Grid 12) := box6980_8_gram49_run32Rows.map Grid.ofRows
private theorem box6980_8_gram49_run32_eq : (box6980_8_gram49_run24.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153)) = box6980_8_gram49_run32 := by decide +kernel

private def box6980_8_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run32.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421))).map Grid.toRows)
private def box6980_8_gram49_run40 : Option (Grid 12) := box6980_8_gram49_run40Rows.map Grid.ofRows
private theorem box6980_8_gram49_run40_eq : (box6980_8_gram49_run32.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421)) = box6980_8_gram49_run40 := by decide +kernel

private def box6980_8_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run40.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163))).map Grid.toRows)
private def box6980_8_gram49_run48 : Option (Grid 12) := box6980_8_gram49_run48Rows.map Grid.ofRows
private theorem box6980_8_gram49_run48_eq : (box6980_8_gram49_run40.bind (run row6980Orientation.signs 8 0xa2b1a271b26121303210b165b1a4a174b163)) = box6980_8_gram49_run48 := by decide +kernel

private def box6980_8_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram49_run48.bind (run row6980Orientation.signs 1 0xa2b1))).map Grid.toRows)
private def box6980_8_gram49_run56 : Option (Grid 12) := box6980_8_gram49_run56Rows.map Grid.ofRows
private theorem box6980_8_gram49_run56_eq : (box6980_8_gram49_run48.bind (run row6980Orientation.signs 1 0xa2b1)) = box6980_8_gram49_run56 := by decide +kernel

private theorem box6980_8_gram49_run : box6980_8_gram48_left.bind (run row6980Orientation.signs 57 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a07176517251325176216521742142302130a174715361536052325150316521) = box6980_8_gram49_run56 :=
  run_from_eq row6980Orientation.signs 8 49 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a07176517251325176216521742142302130a174715361536052325150316521 box6980_8_gram49_run0_eq (run_from_eq row6980Orientation.signs 8 41 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a0717651725132517621652174214230 box6980_8_gram49_run8_eq (run_from_eq row6980Orientation.signs 8 33 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571 box6980_8_gram49_run16_eq (run_from_eq row6980Orientation.signs 8 25 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a27082702130 box6980_8_gram49_run24_eq (run_from_eq row6980Orientation.signs 8 17 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153 box6980_8_gram49_run32_eq (run_from_eq row6980Orientation.signs 8 9 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421 box6980_8_gram49_run40_eq (run_from_eq row6980Orientation.signs 8 1 0xa2b1a271b26121303210b165b1a4a174b163 box6980_8_gram49_run48_eq (box6980_8_gram49_run56_eq)))))))

def box6980_8_gram49 : Tree 12 := .close 57 0xa2b1a271b26121303210b165b1a4a174b163b4536153a172b5627251652174215421423021303210a2b6b286b36586736153b562a651325176216521a270827021303210b586b376a174867370636153a571a07176517251325176216521742142302130a174715361536052325150316521
private theorem box6980_8_gram49_checked : box6980_8_gram49.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram49_run (by decide +kernel)

private def box6980_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram48_right.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275a1747153615350727052725150316521))).map Grid.toRows)
private def box6980_8_gram50_run0 : Option (Grid 12) := box6980_8_gram50_run0Rows.map Grid.ofRows
private theorem box6980_8_gram50_run0_eq : (box6980_8_gram48_right.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275a1747153615350727052725150316521)) = box6980_8_gram50_run0 := by decide +kernel

private def box6980_8_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275))).map Grid.toRows)
private def box6980_8_gram50_run8 : Option (Grid 12) := box6980_8_gram50_run8Rows.map Grid.ofRows
private theorem box6980_8_gram50_run8_eq : (box6980_8_gram50_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275)) = box6980_8_gram50_run8 := by decide +kernel

private def box6980_8_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a57176517251))).map Grid.toRows)
private def box6980_8_gram50_run16 : Option (Grid 12) := box6980_8_gram50_run16Rows.map Grid.ofRows
private theorem box6980_8_gram50_run16_eq : (box6980_8_gram50_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a57176517251)) = box6980_8_gram50_run16 := by decide +kernel

private def box6980_8_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376))).map Grid.toRows)
private def box6980_8_gram50_run24 : Option (Grid 12) := box6980_8_gram50_run24Rows.map Grid.ofRows
private theorem box6980_8_gram50_run24_eq : (box6980_8_gram50_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376)) = box6980_8_gram50_run24 := by decide +kernel

private def box6980_8_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b45381537153615354212170))).map Grid.toRows)
private def box6980_8_gram50_run32 : Option (Grid 12) := box6980_8_gram50_run32Rows.map Grid.ofRows
private theorem box6980_8_gram50_run32_eq : (box6980_8_gram50_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b45381537153615354212170)) = box6980_8_gram50_run32 := by decide +kernel

private def box6980_8_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run32.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164ba))).map Grid.toRows)
private def box6980_8_gram50_run40 : Option (Grid 12) := box6980_8_gram50_run40Rows.map Grid.ofRows
private theorem box6980_8_gram50_run40_eq : (box6980_8_gram50_run32.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164ba)) = box6980_8_gram50_run40 := by decide +kernel

private def box6980_8_gram50_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run40.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b562546184316521542121704230))).map Grid.toRows)
private def box6980_8_gram50_run48 : Option (Grid 12) := box6980_8_gram50_run48Rows.map Grid.ofRows
private theorem box6980_8_gram50_run48_eq : (box6980_8_gram50_run40.bind (run row6980Orientation.signs 8 0x21b6b265b1949184b56484536153b543b562546184316521542121704230)) = box6980_8_gram50_run48 := by decide +kernel

private def box6980_8_gram50_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram50_run48.bind (run row6980Orientation.signs 7 0x21b6b265b1949184b56484536153))).map Grid.toRows)
private def box6980_8_gram50_run56 : Option (Grid 12) := box6980_8_gram50_run56Rows.map Grid.ofRows
private theorem box6980_8_gram50_run56_eq : (box6980_8_gram50_run48.bind (run row6980Orientation.signs 7 0x21b6b265b1949184b56484536153)) = box6980_8_gram50_run56 := by decide +kernel

private theorem box6980_8_gram50_run : box6980_8_gram48_right.bind (run row6980Orientation.signs 63 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275a1747153615350727052725150316521) = box6980_8_gram50_run56 :=
  run_from_eq row6980Orientation.signs 8 55 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275a1747153615350727052725150316521 box6980_8_gram50_run0_eq (run_from_eq row6980Orientation.signs 8 47 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275 box6980_8_gram50_run8_eq (run_from_eq row6980Orientation.signs 8 39 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a57176517251 box6980_8_gram50_run16_eq (run_from_eq row6980Orientation.signs 8 31 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376 box6980_8_gram50_run24_eq (run_from_eq row6980Orientation.signs 8 23 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b45381537153615354212170 box6980_8_gram50_run32_eq (run_from_eq row6980Orientation.signs 8 15 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164ba box6980_8_gram50_run40_eq (run_from_eq row6980Orientation.signs 8 7 0x21b6b265b1949184b56484536153b543b562546184316521542121704230 box6980_8_gram50_run48_eq (box6980_8_gram50_run56_eq)))))))

def box6980_8_gram50 : Tree 12 := .close 63 0x21b6b265b1949184b56484536153b543b56254618431652154212170423064ba3275b465546364517251652164bab432a651b453815371536153542121704230531032103275b365b586b286b376a174867371535072b562a5717651725165217421827042702170423053103275a1747153615350727052725150316521
private theorem box6980_8_gram50_checked : box6980_8_gram50.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram50_run (by decide +kernel)

def box6980_8_gram48 : Tree 12 := .split 4 0x7421875371535431 1 5 (-21033700185458) box6980_8_gram49 box6980_8_gram50
private theorem box6980_8_gram48_checked : box6980_8_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram48_run box6980_8_gram48_left_eq box6980_8_gram48_right_eq box6980_8_gram49_checked box6980_8_gram50_checked

private def box6980_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram47_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_8_gram51_run0 : Option (Grid 12) := box6980_8_gram51_run0Rows.map Grid.ofRows
private theorem box6980_8_gram51_run0_eq : (box6980_8_gram47_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_8_gram51_run0 := by decide +kernel

private theorem box6980_8_gram51_run : box6980_8_gram47_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_8_gram51_run0 :=
  box6980_8_gram51_run0_eq

def box6980_8_gram51 : Tree 12 := .close 1 0x3150
private theorem box6980_8_gram51_checked : box6980_8_gram51.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram51_run (by decide +kernel)

def box6980_8_gram47 : Tree 12 := .split 12 0x423021303210325121303210213050723251403121303210 3 5 (-59260720192898) box6980_8_gram48 box6980_8_gram51
private theorem box6980_8_gram47_checked : box6980_8_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram47_run box6980_8_gram47_left_eq box6980_8_gram47_right_eq box6980_8_gram48_checked box6980_8_gram51_checked

private def box6980_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram46_right.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b286867354737153507240317621827021303210))).map Grid.toRows)
private def box6980_8_gram52_run0 : Option (Grid 12) := box6980_8_gram52_run0Rows.map Grid.ofRows
private theorem box6980_8_gram52_run0_eq : (box6980_8_gram46_right.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b286867354737153507240317621827021303210)) = box6980_8_gram52_run0 := by decide +kernel

private def box6980_8_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram52_run0.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b2868673))).map Grid.toRows)
private def box6980_8_gram52_run8 : Option (Grid 12) := box6980_8_gram52_run8Rows.map Grid.ofRows
private theorem box6980_8_gram52_run8_eq : (box6980_8_gram52_run0.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b2868673)) = box6980_8_gram52_run8 := by decide +kernel

private def box6980_8_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram52_run8.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702130a574a174706374537153b0623251))).map Grid.toRows)
private def box6980_8_gram52_run16 : Option (Grid 12) := box6980_8_gram52_run16Rows.map Grid.ofRows
private theorem box6980_8_gram52_run16_eq : (box6980_8_gram52_run8.bind (run row6980Orientation.signs 8 0x654164baa6516521b4702130a574a174706374537153b0623251)) = box6980_8_gram52_run16 := by decide +kernel

private def box6980_8_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram52_run16.bind (run row6980Orientation.signs 5 0x654164baa6516521b470))).map Grid.toRows)
private def box6980_8_gram52_run24 : Option (Grid 12) := box6980_8_gram52_run24Rows.map Grid.ofRows
private theorem box6980_8_gram52_run24_eq : (box6980_8_gram52_run16.bind (run row6980Orientation.signs 5 0x654164baa6516521b470)) = box6980_8_gram52_run24 := by decide +kernel

private theorem box6980_8_gram52_run : box6980_8_gram46_right.bind (run row6980Orientation.signs 29 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b286867354737153507240317621827021303210) = box6980_8_gram52_run24 :=
  run_from_eq row6980Orientation.signs 8 21 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b286867354737153507240317621827021303210 box6980_8_gram52_run0_eq (run_from_eq row6980Orientation.signs 8 13 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b2868673 box6980_8_gram52_run8_eq (run_from_eq row6980Orientation.signs 8 5 0x654164baa6516521b4702130a574a174706374537153b0623251 box6980_8_gram52_run16_eq (box6980_8_gram52_run24_eq)))

def box6980_8_gram52 : Tree 12 := .close 29 0x654164baa6516521b4702130a574a174706374537153b0623251543176212130541053103210b286867354737153507240317621827021303210
private theorem box6980_8_gram52_checked : box6980_8_gram52.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram52_run (by decide +kernel)

def box6980_8_gram46 : Tree 12 := .split 3 0x725132515031 3 4 (45045204046023) box6980_8_gram47 box6980_8_gram52
private theorem box6980_8_gram46_checked : box6980_8_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram46_run box6980_8_gram46_left_eq box6980_8_gram46_right_eq box6980_8_gram47_checked box6980_8_gram52_checked

private def box6980_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram45_right.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b586327571527251217070637653715272512170531050727052605272515031))).map Grid.toRows)
private def box6980_8_gram53_run0 : Option (Grid 12) := box6980_8_gram53_run0Rows.map Grid.ofRows
private theorem box6980_8_gram53_run0_eq : (box6980_8_gram45_right.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b586327571527251217070637653715272512170531050727052605272515031)) = box6980_8_gram53_run0 := by decide +kernel

private def box6980_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run0.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b5863275715272512170706376537152))).map Grid.toRows)
private def box6980_8_gram53_run8 : Option (Grid 12) := box6980_8_gram53_run8Rows.map Grid.ofRows
private theorem box6980_8_gram53_run8_eq : (box6980_8_gram53_run0.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b5863275715272512170706376537152)) = box6980_8_gram53_run8 := by decide +kernel

private def box6980_8_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run8.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210))).map Grid.toRows)
private def box6980_8_gram53_run16 : Option (Grid 12) := box6980_8_gram53_run16Rows.map Grid.ofRows
private theorem box6980_8_gram53_run16_eq : (box6980_8_gram53_run8.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210)) = box6980_8_gram53_run16 := by decide +kernel

private def box6980_8_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run16.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a1747152725174212130))).map Grid.toRows)
private def box6980_8_gram53_run24 : Option (Grid 12) := box6980_8_gram53_run24Rows.map Grid.ofRows
private theorem box6980_8_gram53_run24_eq : (box6980_8_gram53_run16.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a1747152725174212130)) = box6980_8_gram53_run24 := by decide +kernel

private def box6980_8_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run24.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230))).map Grid.toRows)
private def box6980_8_gram53_run32 : Option (Grid 12) := box6980_8_gram53_run32Rows.map Grid.ofRows
private theorem box6980_8_gram53_run32_eq : (box6980_8_gram53_run24.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230)) = box6980_8_gram53_run32 := by decide +kernel

private def box6980_8_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run32.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a2702130))).map Grid.toRows)
private def box6980_8_gram53_run40 : Option (Grid 12) := box6980_8_gram53_run40Rows.map Grid.ofRows
private theorem box6980_8_gram53_run40_eq : (box6980_8_gram53_run32.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a2702130)) = box6980_8_gram53_run40 := by decide +kernel

private def box6980_8_gram53_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run40.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a174706387536153))).map Grid.toRows)
private def box6980_8_gram53_run48 : Option (Grid 12) := box6980_8_gram53_run48Rows.map Grid.ofRows
private theorem box6980_8_gram53_run48_eq : (box6980_8_gram53_run40.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a174706387536153)) = box6980_8_gram53_run48 := by decide +kernel

private def box6980_8_gram53_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run48.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a651725176216521742182704230))).map Grid.toRows)
private def box6980_8_gram53_run56 : Option (Grid 12) := box6980_8_gram53_run56Rows.map Grid.ofRows
private theorem box6980_8_gram53_run56_eq : (box6980_8_gram53_run48.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a651725176216521742182704230)) = box6980_8_gram53_run56 := by decide +kernel

private def box6980_8_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run56.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a17486737063875361535072))).map Grid.toRows)
private def box6980_8_gram53_run64 : Option (Grid 12) := box6980_8_gram53_run64Rows.map Grid.ofRows
private theorem box6980_8_gram53_run64_eq : (box6980_8_gram53_run56.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a17486737063875361535072)) = box6980_8_gram53_run64 := by decide +kernel

private def box6980_8_gram53_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run64.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b286))).map Grid.toRows)
private def box6980_8_gram53_run72 : Option (Grid 12) := box6980_8_gram53_run72Rows.map Grid.ofRows
private theorem box6980_8_gram53_run72_eq : (box6980_8_gram53_run64.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b286)) = box6980_8_gram53_run72 := by decide +kernel

private def box6980_8_gram53_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run72.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621))).map Grid.toRows)
private def box6980_8_gram53_run80 : Option (Grid 12) := box6980_8_gram53_run80Rows.map Grid.ofRows
private theorem box6980_8_gram53_run80_eq : (box6980_8_gram53_run72.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621)) = box6980_8_gram53_run80 := by decide +kernel

private def box6980_8_gram53_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run80.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a072))).map Grid.toRows)
private def box6980_8_gram53_run88 : Option (Grid 12) := box6980_8_gram53_run88Rows.map Grid.ofRows
private theorem box6980_8_gram53_run88_eq : (box6980_8_gram53_run80.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a072)) = box6980_8_gram53_run88 := by decide +kernel

private def box6980_8_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run88.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a8708270423021305310))).map Grid.toRows)
private def box6980_8_gram53_run96 : Option (Grid 12) := box6980_8_gram53_run96Rows.map Grid.ofRows
private theorem box6980_8_gram53_run96_eq : (box6980_8_gram53_run88.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a8708270423021305310)) = box6980_8_gram53_run96 := by decide +kernel

private def box6980_8_gram53_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run96.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051))).map Grid.toRows)
private def box6980_8_gram53_run104 : Option (Grid 12) := box6980_8_gram53_run104Rows.map Grid.ofRows
private theorem box6980_8_gram53_run104_eq : (box6980_8_gram53_run96.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051)) = box6980_8_gram53_run104 := by decide +kernel

private def box6980_8_gram53_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run104.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072))).map Grid.toRows)
private def box6980_8_gram53_run112 : Option (Grid 12) := box6980_8_gram53_run112Rows.map Grid.ofRows
private theorem box6980_8_gram53_run112_eq : (box6980_8_gram53_run104.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072)) = box6980_8_gram53_run112 := by decide +kernel

private def box6980_8_gram53_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run112.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a086))).map Grid.toRows)
private def box6980_8_gram53_run120 : Option (Grid 12) := box6980_8_gram53_run120Rows.map Grid.ofRows
private theorem box6980_8_gram53_run120_eq : (box6980_8_gram53_run112.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a086)) = box6980_8_gram53_run120 := by decide +kernel

private def box6980_8_gram53_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run120.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621))).map Grid.toRows)
private def box6980_8_gram53_run128 : Option (Grid 12) := box6980_8_gram53_run128Rows.map Grid.ofRows
private theorem box6980_8_gram53_run128_eq : (box6980_8_gram53_run120.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621)) = box6980_8_gram53_run128 := by decide +kernel

private def box6980_8_gram53_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run128.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a174867370638753615350727152))).map Grid.toRows)
private def box6980_8_gram53_run136 : Option (Grid 12) := box6980_8_gram53_run136Rows.map Grid.ofRows
private theorem box6980_8_gram53_run136_eq : (box6980_8_gram53_run128.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a174867370638753615350727152)) = box6980_8_gram53_run136 := by decide +kernel

private def box6980_8_gram53_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run136.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a0868275))).map Grid.toRows)
private def box6980_8_gram53_run144 : Option (Grid 12) := box6980_8_gram53_run144Rows.map Grid.ofRows
private theorem box6980_8_gram53_run144_eq : (box6980_8_gram53_run136.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a0868275)) = box6980_8_gram53_run144 := by decide +kernel

private def box6980_8_gram53_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run144.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a870))).map Grid.toRows)
private def box6980_8_gram53_run152 : Option (Grid 12) := box6980_8_gram53_run152Rows.map Grid.ofRows
private theorem box6980_8_gram53_run152_eq : (box6980_8_gram53_run144.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a870)) = box6980_8_gram53_run152 := by decide +kernel

private def box6980_8_gram53_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run152.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571))).map Grid.toRows)
private def box6980_8_gram53_run160 : Option (Grid 12) := box6980_8_gram53_run160Rows.map Grid.ofRows
private theorem box6980_8_gram53_run160_eq : (box6980_8_gram53_run152.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571)) = box6980_8_gram53_run160 := by decide +kernel

private def box6980_8_gram53_run168Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run160.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153))).map Grid.toRows)
private def box6980_8_gram53_run168 : Option (Grid 12) := box6980_8_gram53_run168Rows.map Grid.ofRows
private theorem box6980_8_gram53_run168_eq : (box6980_8_gram53_run160.bind (run row6980Orientation.signs 8 0xa2b6b286a08682753275b165b1a4a1748673706387536153)) = box6980_8_gram53_run168 := by decide +kernel

private def box6980_8_gram53_run176Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_run168.bind (run row6980Orientation.signs 4 0xa2b6b286a0868275))).map Grid.toRows)
private def box6980_8_gram53_run176 : Option (Grid 12) := box6980_8_gram53_run176Rows.map Grid.ofRows
private theorem box6980_8_gram53_run176_eq : (box6980_8_gram53_run168.bind (run row6980Orientation.signs 4 0xa2b6b286a0868275)) = box6980_8_gram53_run176 := by decide +kernel

private theorem box6980_8_gram53_run : box6980_8_gram45_right.bind (run row6980Orientation.signs 180 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b586327571527251217070637653715272512170531050727052605272515031) = box6980_8_gram53_run176 :=
  run_from_eq row6980Orientation.signs 8 172 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b586327571527251217070637653715272512170531050727052605272515031 box6980_8_gram53_run0_eq (run_from_eq row6980Orientation.signs 8 164 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b5863275715272512170706376537152 box6980_8_gram53_run8_eq (run_from_eq row6980Orientation.signs 8 156 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210 box6980_8_gram53_run16_eq (run_from_eq row6980Orientation.signs 8 148 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a1747152725174212130 box6980_8_gram53_run24_eq (run_from_eq row6980Orientation.signs 8 140 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230 box6980_8_gram53_run32_eq (run_from_eq row6980Orientation.signs 8 132 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a2702130 box6980_8_gram53_run40_eq (run_from_eq row6980Orientation.signs 8 124 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a174706387536153 box6980_8_gram53_run48_eq (run_from_eq row6980Orientation.signs 8 116 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a651725176216521742182704230 box6980_8_gram53_run56_eq (run_from_eq row6980Orientation.signs 8 108 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a17486737063875361535072 box6980_8_gram53_run64_eq (run_from_eq row6980Orientation.signs 8 100 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b286 box6980_8_gram53_run72_eq (run_from_eq row6980Orientation.signs 8 92 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621 box6980_8_gram53_run80_eq (run_from_eq row6980Orientation.signs 8 84 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a072 box6980_8_gram53_run88_eq (run_from_eq row6980Orientation.signs 8 76 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a8708270423021305310 box6980_8_gram53_run96_eq (run_from_eq row6980Orientation.signs 8 68 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051 box6980_8_gram53_run104_eq (run_from_eq row6980Orientation.signs 8 60 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072 box6980_8_gram53_run112_eq (run_from_eq row6980Orientation.signs 8 52 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a086 box6980_8_gram53_run120_eq (run_from_eq row6980Orientation.signs 8 44 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621 box6980_8_gram53_run128_eq (run_from_eq row6980Orientation.signs 8 36 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a174867370638753615350727152 box6980_8_gram53_run136_eq (run_from_eq row6980Orientation.signs 8 28 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a0868275 box6980_8_gram53_run144_eq (run_from_eq row6980Orientation.signs 8 20 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a870 box6980_8_gram53_run152_eq (run_from_eq row6980Orientation.signs 8 12 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571 box6980_8_gram53_run160_eq (run_from_eq row6980Orientation.signs 8 4 0xa2b6b286a08682753275b165b1a4a1748673706387536153 box6980_8_gram53_run168_eq (box6980_8_gram53_run176_eq))))))))))))))))))))))

private def box6980_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram53_run176 0 0 3 4 (45045204046023) false).map Grid.toRows)
private def box6980_8_gram53_left : Option (Grid 12) := box6980_8_gram53_leftRows.map Grid.ofRows
private theorem box6980_8_gram53_left_eq : splitChild? row6980Orientation.signs box6980_8_gram53_run176 0 0 3 4 (45045204046023) false = box6980_8_gram53_left := by decide +kernel

private def box6980_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_8_gram53_run176 0 0 3 4 (45045204046023) true).map Grid.toRows)
private def box6980_8_gram53_right : Option (Grid 12) := box6980_8_gram53_rightRows.map Grid.ofRows
private theorem box6980_8_gram53_right_eq : splitChild? row6980Orientation.signs box6980_8_gram53_run176 0 0 3 4 (45045204046023) true = box6980_8_gram53_right := by decide +kernel

private def box6980_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_left.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a65172516051743140317621652174a0a8708270213053103210))).map Grid.toRows)
private def box6980_8_gram54_run0 : Option (Grid 12) := box6980_8_gram54_run0Rows.map Grid.ofRows
private theorem box6980_8_gram54_run0_eq : (box6980_8_gram53_left.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a65172516051743140317621652174a0a8708270213053103210)) = box6980_8_gram54_run0 := by decide +kernel

private def box6980_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run0.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a6517251605174314031))).map Grid.toRows)
private def box6980_8_gram54_run8 : Option (Grid 12) := box6980_8_gram54_run8Rows.map Grid.ofRows
private theorem box6980_8_gram54_run8_eq : (box6980_8_gram54_run0.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a6517251605174314031)) = box6980_8_gram54_run8 := by decide +kernel

private def box6980_8_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run8.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1))).map Grid.toRows)
private def box6980_8_gram54_run16 : Option (Grid 12) := box6980_8_gram54_run16Rows.map Grid.ofRows
private theorem box6980_8_gram54_run16_eq : (box6980_8_gram54_run8.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1)) = box6980_8_gram54_run16 := by decide +kernel

private def box6980_8_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run16.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a174867370638753))).map Grid.toRows)
private def box6980_8_gram54_run24 : Option (Grid 12) := box6980_8_gram54_run24Rows.map Grid.ofRows
private theorem box6980_8_gram54_run24_eq : (box6980_8_gram54_run16.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a174867370638753)) = box6980_8_gram54_run24 := by decide +kernel

private def box6980_8_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run24.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210))).map Grid.toRows)
private def box6980_8_gram54_run32 : Option (Grid 12) := box6980_8_gram54_run32Rows.map Grid.ofRows
private theorem box6980_8_gram54_run32_eq : (box6980_8_gram54_run24.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210)) = box6980_8_gram54_run32 := by decide +kernel

private def box6980_8_gram54_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run32.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251))).map Grid.toRows)
private def box6980_8_gram54_run40 : Option (Grid 12) := box6980_8_gram54_run40Rows.map Grid.ofRows
private theorem box6980_8_gram54_run40_eq : (box6980_8_gram54_run32.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251)) = box6980_8_gram54_run40 := by decide +kernel

private def box6980_8_gram54_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run40.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a17486737063))).map Grid.toRows)
private def box6980_8_gram54_run48 : Option (Grid 12) := box6980_8_gram54_run48Rows.map Grid.ofRows
private theorem box6980_8_gram54_run48_eq : (box6980_8_gram54_run40.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a17486737063)) = box6980_8_gram54_run48 := by decide +kernel

private def box6980_8_gram54_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run48.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a17021303210))).map Grid.toRows)
private def box6980_8_gram54_run56 : Option (Grid 12) := box6980_8_gram54_run56Rows.map Grid.ofRows
private theorem box6980_8_gram54_run56_eq : (box6980_8_gram54_run48.bind (run row6980Orientation.signs 8 0xa542a5715471a27142717251a241542174a0a17021303210)) = box6980_8_gram54_run56 := by decide +kernel

private def box6980_8_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram54_run56.bind (run row6980Orientation.signs 4 0xa542a5715471a271))).map Grid.toRows)
private def box6980_8_gram54_run64 : Option (Grid 12) := box6980_8_gram54_run64Rows.map Grid.ofRows
private theorem box6980_8_gram54_run64_eq : (box6980_8_gram54_run56.bind (run row6980Orientation.signs 4 0xa542a5715471a271)) = box6980_8_gram54_run64 := by decide +kernel

private theorem box6980_8_gram54_run : box6980_8_gram53_left.bind (run row6980Orientation.signs 68 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a65172516051743140317621652174a0a8708270213053103210) = box6980_8_gram54_run64 :=
  run_from_eq row6980Orientation.signs 8 60 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a65172516051743140317621652174a0a8708270213053103210 box6980_8_gram54_run0_eq (run_from_eq row6980Orientation.signs 8 52 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a6517251605174314031 box6980_8_gram54_run8_eq (run_from_eq row6980Orientation.signs 8 44 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1 box6980_8_gram54_run16_eq (run_from_eq row6980Orientation.signs 8 36 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a174867370638753 box6980_8_gram54_run24_eq (run_from_eq row6980Orientation.signs 8 28 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210 box6980_8_gram54_run32_eq (run_from_eq row6980Orientation.signs 8 20 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251 box6980_8_gram54_run40_eq (run_from_eq row6980Orientation.signs 8 12 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a17486737063 box6980_8_gram54_run48_eq (run_from_eq row6980Orientation.signs 8 4 0xa542a5715471a27142717251a241542174a0a17021303210 box6980_8_gram54_run56_eq (box6980_8_gram54_run64_eq))))))))

def box6980_8_gram54 : Tree 12 := .close 68 0xa542a5715471a27142717251a241542174a0a1702130321042a740a7a2b6a0863275a1748673706371527132b2a1a271a0714071a6517251605174317621652174a0a87021303210a2b6a0863275b1a4a1748673706387536153a17250727152615280527132b2a1a571a271a071a65172516051743140317621652174a0a8708270213053103210
private theorem box6980_8_gram54_checked : box6980_8_gram54.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box6980_8_gram54_run (by decide +kernel)

private def box6980_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram53_right.bind (run row6980Orientation.signs 8 0x654164ba61525471a651b47021303275a174b062615274327132b2a1a571a27172514231403121303210))).map Grid.toRows)
private def box6980_8_gram55_run0 : Option (Grid 12) := box6980_8_gram55_run0Rows.map Grid.ofRows
private theorem box6980_8_gram55_run0_eq : (box6980_8_gram53_right.bind (run row6980Orientation.signs 8 0x654164ba61525471a651b47021303275a174b062615274327132b2a1a571a27172514231403121303210)) = box6980_8_gram55_run0 := by decide +kernel

private def box6980_8_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram55_run0.bind (run row6980Orientation.signs 8 0x654164ba61525471a651b47021303275a174b062615274327132))).map Grid.toRows)
private def box6980_8_gram55_run8 : Option (Grid 12) := box6980_8_gram55_run8Rows.map Grid.ofRows
private theorem box6980_8_gram55_run8_eq : (box6980_8_gram55_run0.bind (run row6980Orientation.signs 8 0x654164ba61525471a651b47021303275a174b062615274327132)) = box6980_8_gram55_run8 := by decide +kernel

private def box6980_8_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram55_run8.bind (run row6980Orientation.signs 5 0x654164ba61525471a651))).map Grid.toRows)
private def box6980_8_gram55_run16 : Option (Grid 12) := box6980_8_gram55_run16Rows.map Grid.ofRows
private theorem box6980_8_gram55_run16_eq : (box6980_8_gram55_run8.bind (run row6980Orientation.signs 5 0x654164ba61525471a651)) = box6980_8_gram55_run16 := by decide +kernel

private theorem box6980_8_gram55_run : box6980_8_gram53_right.bind (run row6980Orientation.signs 21 0x654164ba61525471a651b47021303275a174b062615274327132b2a1a571a27172514231403121303210) = box6980_8_gram55_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x654164ba61525471a651b47021303275a174b062615274327132b2a1a571a27172514231403121303210 box6980_8_gram55_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x654164ba61525471a651b47021303275a174b062615274327132 box6980_8_gram55_run8_eq (box6980_8_gram55_run16_eq))

def box6980_8_gram55 : Tree 12 := .close 21 0x654164ba61525471a651b47021303275a174b062615274327132b2a1a571a27172514231403121303210
private theorem box6980_8_gram55_checked : box6980_8_gram55.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram55_run (by decide +kernel)

def box6980_8_gram53 : Tree 12 := .split 180 0xa2b6b286a08682753275b165b1a4a1748673706387536153a1725072b5627152615280527132a571a071a651725160517621652174a0a8708270213053103210a2b6b286a08682753275a17486737063875361535072715280527132a571a071a651725160517621652174a0a8708270213053103210a08682753275a17486737063875361535072715280527132a571a071a65172516051762165217421a87082704230213053103210a87582753275a17470636153a0725072715280527132a571a07172517621742182704230213053103210a2b6b28682753275a174867370638753615350727152a6517251762165217421827042302130531032103275a17470638753615350727152a571725176217421a270213032103275a1747152a071725174214230213032103275a174715272517421213032103275b15271527251423021303210b586327571527251217070637653715272512170531050727052605272515031 3 4 (45045204046023) box6980_8_gram54 box6980_8_gram55
private theorem box6980_8_gram53_checked : box6980_8_gram53.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram53_run box6980_8_gram53_left_eq box6980_8_gram53_right_eq box6980_8_gram54_checked box6980_8_gram55_checked

def box6980_8_gram45 : Tree 12 := .split 18 0x217072858265706376216521827021704210728582657063643140317621652182702170 1 5 (-5461453700762) box6980_8_gram46 box6980_8_gram53
private theorem box6980_8_gram45_checked : box6980_8_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box6980_8_gram45_run box6980_8_gram45_left_eq box6980_8_gram45_right_eq box6980_8_gram46_checked box6980_8_gram53_checked

private def box6980_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram44_right.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b28672858673547370634031762182702170))).map Grid.toRows)
private def box6980_8_gram56_run0 : Option (Grid 12) := box6980_8_gram56_run0Rows.map Grid.ofRows
private theorem box6980_8_gram56_run0_eq : (box6980_8_gram44_right.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b28672858673547370634031762182702170)) = box6980_8_gram56_run0 := by decide +kernel

private def box6980_8_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram56_run0.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b286))).map Grid.toRows)
private def box6980_8_gram56_run8 : Option (Grid 12) := box6980_8_gram56_run8Rows.map Grid.ofRows
private theorem box6980_8_gram56_run8_eq : (box6980_8_gram56_run0.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b286)) = box6980_8_gram56_run8 := by decide +kernel

private def box6980_8_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram56_run8.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b0624351))).map Grid.toRows)
private def box6980_8_gram56_run16 : Option (Grid 12) := box6980_8_gram56_run16Rows.map Grid.ofRows
private theorem box6980_8_gram56_run16_eq : (box6980_8_gram56_run8.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b0624351)) = box6980_8_gram56_run16 := by decide +kernel

private def box6980_8_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram56_run16.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285))).map Grid.toRows)
private def box6980_8_gram56_run24 : Option (Grid 12) := box6980_8_gram56_run24Rows.map Grid.ofRows
private theorem box6980_8_gram56_run24_eq : (box6980_8_gram56_run16.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285)) = box6980_8_gram56_run24 := by decide +kernel

private def box6980_8_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram56_run24.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043))).map Grid.toRows)
private def box6980_8_gram56_run32 : Option (Grid 12) := box6980_8_gram56_run32Rows.map Grid.ofRows
private theorem box6980_8_gram56_run32_eq : (box6980_8_gram56_run24.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043)) = box6980_8_gram56_run32 := by decide +kernel

private def box6980_8_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_8_gram56_run32.bind (run row6980Orientation.signs 2 0x65415420))).map Grid.toRows)
private def box6980_8_gram56_run40 : Option (Grid 12) := box6980_8_gram56_run40Rows.map Grid.ofRows
private theorem box6980_8_gram56_run40_eq : (box6980_8_gram56_run32.bind (run row6980Orientation.signs 2 0x65415420)) = box6980_8_gram56_run40 := by decide +kernel

private theorem box6980_8_gram56_run : box6980_8_gram44_right.bind (run row6980Orientation.signs 42 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b28672858673547370634031762182702170) = box6980_8_gram56_run40 :=
  run_from_eq row6980Orientation.signs 8 34 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b28672858673547370634031762182702170 box6980_8_gram56_run0_eq (run_from_eq row6980Orientation.signs 8 26 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b286 box6980_8_gram56_run8_eq (run_from_eq row6980Orientation.signs 8 18 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b0624351 box6980_8_gram56_run16_eq (run_from_eq row6980Orientation.signs 8 10 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285 box6980_8_gram56_run24_eq (run_from_eq row6980Orientation.signs 8 2 0x6541542064ba4298928582758753845395435043 box6980_8_gram56_run32_eq (box6980_8_gram56_run40_eq)))))

def box6980_8_gram56 : Tree 12 := .close 42 0x6541542064ba4298928582758753845395435043a6514351843140316521b47082707285a5745374a174547374535143b06243515431542182702170423064204210b28672858673547370634031762182702170
private theorem box6980_8_gram56_checked : box6980_8_gram56.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box6980_8_gram56_run (by decide +kernel)

def box6980_8_gram44 : Tree 12 := .split 18 0x728570637621827021707285826565218270728582707285826587538270538770638753 3 4 (67859373693954) box6980_8_gram45 box6980_8_gram56
theorem box6980_8_gram44_checked : box6980_8_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box6980_8_gram44_run box6980_8_gram44_left_eq box6980_8_gram44_right_eq box6980_8_gram45_checked box6980_8_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
