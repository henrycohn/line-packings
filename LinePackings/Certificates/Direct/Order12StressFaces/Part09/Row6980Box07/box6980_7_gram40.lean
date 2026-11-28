module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box07.Bounds

/-! # Gram checks for row 6980 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram12_right.bind (run row6980Orientation.signs 8 0x728532758270728582707285827072858265875365218270538770638753))).map Grid.toRows)
private def box6980_7_gram40_run0 : Option (Grid 12) := box6980_7_gram40_run0Rows.map Grid.ofRows
private theorem box6980_7_gram40_run0_eq : (box6980_7_gram12_right.bind (run row6980Orientation.signs 8 0x728532758270728582707285827072858265875365218270538770638753)) = box6980_7_gram40_run0 := by decide +kernel

private def box6980_7_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram40_run0.bind (run row6980Orientation.signs 7 0x7285327582707285827072858270))).map Grid.toRows)
private def box6980_7_gram40_run8 : Option (Grid 12) := box6980_7_gram40_run8Rows.map Grid.ofRows
private theorem box6980_7_gram40_run8_eq : (box6980_7_gram40_run0.bind (run row6980Orientation.signs 7 0x7285327582707285827072858270)) = box6980_7_gram40_run8 := by decide +kernel

private theorem box6980_7_gram40_run : box6980_7_gram12_right.bind (run row6980Orientation.signs 15 0x728532758270728582707285827072858265875365218270538770638753) = box6980_7_gram40_run8 :=
  run_from_eq row6980Orientation.signs 8 7 0x728532758270728582707285827072858265875365218270538770638753 box6980_7_gram40_run0_eq (box6980_7_gram40_run8_eq)

private def box6980_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram40_run8 0 0 3 4 (67263995620296) false).map Grid.toRows)
private def box6980_7_gram40_left : Option (Grid 12) := box6980_7_gram40_leftRows.map Grid.ofRows
private theorem box6980_7_gram40_left_eq : splitChild? row6980Orientation.signs box6980_7_gram40_run8 0 0 3 4 (67263995620296) false = box6980_7_gram40_left := by decide +kernel

private def box6980_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram40_run8 0 0 3 4 (67263995620296) true).map Grid.toRows)
private def box6980_7_gram40_right : Option (Grid 12) := box6980_7_gram40_rightRows.map Grid.ofRows
private theorem box6980_7_gram40_right_eq : splitChild? row6980Orientation.signs box6980_7_gram40_run8 0 0 3 4 (67263995620296) true = box6980_7_gram40_right := by decide +kernel

private def box6980_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram40_left.bind (run row6980Orientation.signs 4 0x4210643140312130))).map Grid.toRows)
private def box6980_7_gram41_run0 : Option (Grid 12) := box6980_7_gram41_run0Rows.map Grid.ofRows
private theorem box6980_7_gram41_run0_eq : (box6980_7_gram40_left.bind (run row6980Orientation.signs 4 0x4210643140312130)) = box6980_7_gram41_run0 := by decide +kernel

private theorem box6980_7_gram41_run : box6980_7_gram40_left.bind (run row6980Orientation.signs 4 0x4210643140312130) = box6980_7_gram41_run0 :=
  box6980_7_gram41_run0_eq

private def box6980_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram41_run0 0 0 1 5 (-5875156480713) false).map Grid.toRows)
private def box6980_7_gram41_left : Option (Grid 12) := box6980_7_gram41_leftRows.map Grid.ofRows
private theorem box6980_7_gram41_left_eq : splitChild? row6980Orientation.signs box6980_7_gram41_run0 0 0 1 5 (-5875156480713) false = box6980_7_gram41_left := by decide +kernel

private def box6980_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram41_run0 0 0 1 5 (-5875156480713) true).map Grid.toRows)
private def box6980_7_gram41_right : Option (Grid 12) := box6980_7_gram41_rightRows.map Grid.ofRows
private theorem box6980_7_gram41_right_eq : splitChild? row6980Orientation.signs box6980_7_gram41_run0 0 0 1 5 (-5875156480713) true = box6980_7_gram41_right := by decide +kernel

private def box6980_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram41_left.bind (run row6980Orientation.signs 8 0x325121303210b28681758673875371535371325176218270213032107251325121303210706387537153325121306052537176513251503121303210))).map Grid.toRows)
private def box6980_7_gram42_run0 : Option (Grid 12) := box6980_7_gram42_run0Rows.map Grid.ofRows
private theorem box6980_7_gram42_run0_eq : (box6980_7_gram41_left.bind (run row6980Orientation.signs 8 0x325121303210b28681758673875371535371325176218270213032107251325121303210706387537153325121306052537176513251503121303210)) = box6980_7_gram42_run0 := by decide +kernel

private def box6980_7_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram42_run0.bind (run row6980Orientation.signs 8 0x325121303210b286817586738753715353713251762182702130321072513251213032107063875371533251))).map Grid.toRows)
private def box6980_7_gram42_run8 : Option (Grid 12) := box6980_7_gram42_run8Rows.map Grid.ofRows
private theorem box6980_7_gram42_run8_eq : (box6980_7_gram42_run0.bind (run row6980Orientation.signs 8 0x325121303210b286817586738753715353713251762182702130321072513251213032107063875371533251)) = box6980_7_gram42_run8 := by decide +kernel

private def box6980_7_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram42_run8.bind (run row6980Orientation.signs 8 0x325121303210b2868175867387537153537132517621827021303210))).map Grid.toRows)
private def box6980_7_gram42_run16 : Option (Grid 12) := box6980_7_gram42_run16Rows.map Grid.ofRows
private theorem box6980_7_gram42_run16_eq : (box6980_7_gram42_run8.bind (run row6980Orientation.signs 8 0x325121303210b2868175867387537153537132517621827021303210)) = box6980_7_gram42_run16 := by decide +kernel

private def box6980_7_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram42_run16.bind (run row6980Orientation.signs 6 0x325121303210b28681758673))).map Grid.toRows)
private def box6980_7_gram42_run24 : Option (Grid 12) := box6980_7_gram42_run24Rows.map Grid.ofRows
private theorem box6980_7_gram42_run24_eq : (box6980_7_gram42_run16.bind (run row6980Orientation.signs 6 0x325121303210b28681758673)) = box6980_7_gram42_run24 := by decide +kernel

private theorem box6980_7_gram42_run : box6980_7_gram41_left.bind (run row6980Orientation.signs 30 0x325121303210b28681758673875371535371325176218270213032107251325121303210706387537153325121306052537176513251503121303210) = box6980_7_gram42_run24 :=
  run_from_eq row6980Orientation.signs 8 22 0x325121303210b28681758673875371535371325176218270213032107251325121303210706387537153325121306052537176513251503121303210 box6980_7_gram42_run0_eq (run_from_eq row6980Orientation.signs 8 14 0x325121303210b286817586738753715353713251762182702130321072513251213032107063875371533251 box6980_7_gram42_run8_eq (run_from_eq row6980Orientation.signs 8 6 0x325121303210b2868175867387537153537132517621827021303210 box6980_7_gram42_run16_eq (box6980_7_gram42_run24_eq)))

private def box6980_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram42_run24 0 0 3 4 (44205298546538) false).map Grid.toRows)
private def box6980_7_gram42_left : Option (Grid 12) := box6980_7_gram42_leftRows.map Grid.ofRows
private theorem box6980_7_gram42_left_eq : splitChild? row6980Orientation.signs box6980_7_gram42_run24 0 0 3 4 (44205298546538) false = box6980_7_gram42_left := by decide +kernel

private def box6980_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram42_run24 0 0 3 4 (44205298546538) true).map Grid.toRows)
private def box6980_7_gram42_right : Option (Grid 12) := box6980_7_gram42_rightRows.map Grid.ofRows
private theorem box6980_7_gram42_right_eq : splitChild? row6980Orientation.signs box6980_7_gram42_run24 0 0 3 4 (44205298546538) true = box6980_7_gram42_right := by decide +kernel

private def box6980_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram42_left.bind (run row6980Orientation.signs 4 0x7483507284314031))).map Grid.toRows)
private def box6980_7_gram43_run0 : Option (Grid 12) := box6980_7_gram43_run0Rows.map Grid.ofRows
private theorem box6980_7_gram43_run0_eq : (box6980_7_gram42_left.bind (run row6980Orientation.signs 4 0x7483507284314031)) = box6980_7_gram43_run0 := by decide +kernel

private theorem box6980_7_gram43_run : box6980_7_gram42_left.bind (run row6980Orientation.signs 4 0x7483507284314031) = box6980_7_gram43_run0 :=
  box6980_7_gram43_run0_eq

private def box6980_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram43_run0 0 0 3 5 (-59072304628842) false).map Grid.toRows)
private def box6980_7_gram43_left : Option (Grid 12) := box6980_7_gram43_leftRows.map Grid.ofRows
private theorem box6980_7_gram43_left_eq : splitChild? row6980Orientation.signs box6980_7_gram43_run0 0 0 3 5 (-59072304628842) false = box6980_7_gram43_left := by decide +kernel

private def box6980_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram43_run0 0 0 3 5 (-59072304628842) true).map Grid.toRows)
private def box6980_7_gram43_right : Option (Grid 12) := box6980_7_gram43_rightRows.map Grid.ofRows
private theorem box6980_7_gram43_right_eq : splitChild? row6980Orientation.signs box6980_7_gram43_run0 0 0 3 5 (-59072304628842) true = box6980_7_gram43_right := by decide +kernel

private def box6980_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram43_left.bind (run row6980Orientation.signs 2 0x87535431))).map Grid.toRows)
private def box6980_7_gram44_run0 : Option (Grid 12) := box6980_7_gram44_run0Rows.map Grid.ofRows
private theorem box6980_7_gram44_run0_eq : (box6980_7_gram43_left.bind (run row6980Orientation.signs 2 0x87535431)) = box6980_7_gram44_run0 := by decide +kernel

private theorem box6980_7_gram44_run : box6980_7_gram43_left.bind (run row6980Orientation.signs 2 0x87535431) = box6980_7_gram44_run0 :=
  box6980_7_gram44_run0_eq

private def box6980_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram44_run0 0 0 1 5 (-21553584624456) false).map Grid.toRows)
private def box6980_7_gram44_left : Option (Grid 12) := box6980_7_gram44_leftRows.map Grid.ofRows
private theorem box6980_7_gram44_left_eq : splitChild? row6980Orientation.signs box6980_7_gram44_run0 0 0 1 5 (-21553584624456) false = box6980_7_gram44_left := by decide +kernel

private def box6980_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_7_gram44_run0 0 0 1 5 (-21553584624456) true).map Grid.toRows)
private def box6980_7_gram44_right : Option (Grid 12) := box6980_7_gram44_rightRows.map Grid.ofRows
private theorem box6980_7_gram44_right_eq : splitChild? row6980Orientation.signs box6980_7_gram44_run0 0 0 1 5 (-21553584624456) true = box6980_7_gram44_right := by decide +kernel

private def box6980_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram44_left.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a57176517251325176216521742142302130a174715361536052325150316521))).map Grid.toRows)
private def box6980_7_gram45_run0 : Option (Grid 12) := box6980_7_gram45_run0Rows.map Grid.ofRows
private theorem box6980_7_gram45_run0_eq : (box6980_7_gram44_left.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a57176517251325176216521742142302130a174715361536052325150316521)) = box6980_7_gram45_run0 := by decide +kernel

private def box6980_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run0.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a5717651725132517621652174214230))).map Grid.toRows)
private def box6980_7_gram45_run8 : Option (Grid 12) := box6980_7_gram45_run8Rows.map Grid.ofRows
private theorem box6980_7_gram45_run8_eq : (box6980_7_gram45_run0.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a5717651725132517621652174214230)) = box6980_7_gram45_run8 := by decide +kernel

private def box6980_7_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run8.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153))).map Grid.toRows)
private def box6980_7_gram45_run16 : Option (Grid 12) := box6980_7_gram45_run16Rows.map Grid.ofRows
private theorem box6980_7_gram45_run16_eq : (box6980_7_gram45_run8.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153)) = box6980_7_gram45_run16 := by decide +kernel

private def box6980_7_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run16.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a65172513251762165218270))).map Grid.toRows)
private def box6980_7_gram45_run24 : Option (Grid 12) := box6980_7_gram45_run24Rows.map Grid.ofRows
private theorem box6980_7_gram45_run24_eq : (box6980_7_gram45_run16.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a65172513251762165218270)) = box6980_7_gram45_run24 := by decide +kernel

private def box6980_7_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run24.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b3658673))).map Grid.toRows)
private def box6980_7_gram45_run32 : Option (Grid 12) := box6980_7_gram45_run32Rows.map Grid.ofRows
private theorem box6980_7_gram45_run32_eq : (box6980_7_gram45_run24.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b3658673)) = box6980_7_gram45_run32 := by decide +kernel

private def box6980_7_gram45_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run32.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b15265217421))).map Grid.toRows)
private def box6980_7_gram45_run40 : Option (Grid 12) := box6980_7_gram45_run40Rows.map Grid.ofRows
private theorem box6980_7_gram45_run40_eq : (box6980_7_gram45_run32.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b15265217421)) = box6980_7_gram45_run40 := by decide +kernel

private def box6980_7_gram45_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run40.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174))).map Grid.toRows)
private def box6980_7_gram45_run48 : Option (Grid 12) := box6980_7_gram45_run48Rows.map Grid.ofRows
private theorem box6980_7_gram45_run48_eq : (box6980_7_gram45_run40.bind (run row6980Orientation.signs 8 0xb871b861b761b721762161baa1b6b1658165b1a4a174)) = box6980_7_gram45_run48 := by decide +kernel

private def box6980_7_gram45_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram45_run48.bind (run row6980Orientation.signs 3 0xb871b861b761))).map Grid.toRows)
private def box6980_7_gram45_run56 : Option (Grid 12) := box6980_7_gram45_run56Rows.map Grid.ofRows
private theorem box6980_7_gram45_run56_eq : (box6980_7_gram45_run48.bind (run row6980Orientation.signs 3 0xb871b861b761)) = box6980_7_gram45_run56 := by decide +kernel

private theorem box6980_7_gram45_run : box6980_7_gram44_left.bind (run row6980Orientation.signs 59 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a57176517251325176216521742142302130a174715361536052325150316521) = box6980_7_gram45_run56 :=
  run_from_eq row6980Orientation.signs 8 51 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a57176517251325176216521742142302130a174715361536052325150316521 box6980_7_gram45_run0_eq (run_from_eq row6980Orientation.signs 8 43 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a5717651725132517621652174214230 box6980_7_gram45_run8_eq (run_from_eq row6980Orientation.signs 8 35 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153 box6980_7_gram45_run16_eq (run_from_eq row6980Orientation.signs 8 27 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a65172513251762165218270 box6980_7_gram45_run24_eq (run_from_eq row6980Orientation.signs 8 19 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b3658673 box6980_7_gram45_run32_eq (run_from_eq row6980Orientation.signs 8 11 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b15265217421 box6980_7_gram45_run40_eq (run_from_eq row6980Orientation.signs 8 3 0xb871b861b761b721762161baa1b6b1658165b1a4a174 box6980_7_gram45_run48_eq (box6980_7_gram45_run56_eq)))))))

def box6980_7_gram45 : Tree 12 := .close 59 0xb871b861b761b721762161baa1b6b1658165b1a4a174b4536153a172b562b162b152652174215421423021303210a2b6b286b36586736153b562a6517251325176216521827021303210b586b376a174867370636153a57176517251325176216521742142302130a174715361536052325150316521
private theorem box6980_7_gram45_checked : box6980_7_gram45.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box6980_7_gram45_run (by decide +kernel)

private def box6980_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram44_right.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310715361535072b5627052725150316521))).map Grid.toRows)
private def box6980_7_gram46_run0 : Option (Grid 12) := box6980_7_gram46_run0Rows.map Grid.ofRows
private theorem box6980_7_gram46_run0_eq : (box6980_7_gram44_right.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310715361535072b5627052725150316521)) = box6980_7_gram46_run0 := by decide +kernel

private def box6980_7_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram46_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310))).map Grid.toRows)
private def box6980_7_gram46_run8 : Option (Grid 12) := box6980_7_gram46_run8Rows.map Grid.ofRows
private theorem box6980_7_gram46_run8_eq : (box6980_7_gram46_run0.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310)) = box6980_7_gram46_run8 := by decide +kernel

private def box6980_7_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram46_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b15272515431))).map Grid.toRows)
private def box6980_7_gram46_run16 : Option (Grid 12) := box6980_7_gram46_run16Rows.map Grid.ofRows
private theorem box6980_7_gram46_run16_eq : (box6980_7_gram46_run8.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b15272515431)) = box6980_7_gram46_run16 := by decide +kernel

private def box6980_7_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram46_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b376))).map Grid.toRows)
private def box6980_7_gram46_run24 : Option (Grid 12) := box6980_7_gram46_run24Rows.map Grid.ofRows
private theorem box6980_7_gram46_run24_eq : (box6980_7_gram46_run16.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b376)) = box6980_7_gram46_run24 := by decide +kernel

private def box6980_7_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram46_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a5716451))).map Grid.toRows)
private def box6980_7_gram46_run32 : Option (Grid 12) := box6980_7_gram46_run32Rows.map Grid.ofRows
private theorem box6980_7_gram46_run32_eq : (box6980_7_gram46_run24.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a5716451)) = box6980_7_gram46_run32 := by decide +kernel

private def box6980_7_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram46_run32.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461))).map Grid.toRows)
private def box6980_7_gram46_run40 : Option (Grid 12) := box6980_7_gram46_run40Rows.map Grid.ofRows
private theorem box6980_7_gram46_run40_eq : (box6980_7_gram46_run32.bind (run row6980Orientation.signs 8 0x21b6b265b1a4b564b543a172546164baa2b6b432b461)) = box6980_7_gram46_run40 := by decide +kernel

private def box6980_7_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram46_run40.bind (run row6980Orientation.signs 3 0x21b6b265b1a4))).map Grid.toRows)
private def box6980_7_gram46_run48 : Option (Grid 12) := box6980_7_gram46_run48Rows.map Grid.ofRows
private theorem box6980_7_gram46_run48_eq : (box6980_7_gram46_run40.bind (run row6980Orientation.signs 3 0x21b6b265b1a4)) = box6980_7_gram46_run48 := by decide +kernel

private theorem box6980_7_gram46_run : box6980_7_gram44_right.bind (run row6980Orientation.signs 51 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310715361535072b5627052725150316521) = box6980_7_gram46_run48 :=
  run_from_eq row6980Orientation.signs 8 43 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310715361535072b5627052725150316521 box6980_7_gram46_run0_eq (run_from_eq row6980Orientation.signs 8 35 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310 box6980_7_gram46_run8_eq (run_from_eq row6980Orientation.signs 8 27 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b15272515431 box6980_7_gram46_run16_eq (run_from_eq row6980Orientation.signs 8 19 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b376 box6980_7_gram46_run24_eq (run_from_eq row6980Orientation.signs 8 11 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a5716451 box6980_7_gram46_run32_eq (run_from_eq row6980Orientation.signs 8 3 0x21b6b265b1a4b564b543a172546164baa2b6b432b461 box6980_7_gram46_run40_eq (box6980_7_gram46_run48_eq))))))

def box6980_7_gram46 : Tree 12 := .close 51 0x21b6b265b1a4b564b543a172546164baa2b6b432b461a6513210b365b1656153b562a571645165215421217042305310b586b286b3763275a174867361535072b1527251543176216521742182704270217042305310715361535072b5627052725150316521
private theorem box6980_7_gram46_checked : box6980_7_gram46.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram44_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram46_run (by decide +kernel)

def box6980_7_gram44 : Tree 12 := .split 2 0x87535431 1 5 (-21553584624456) box6980_7_gram45 box6980_7_gram46
private theorem box6980_7_gram44_checked : box6980_7_gram44.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram43_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram44_run box6980_7_gram44_left_eq box6980_7_gram44_right_eq box6980_7_gram45_checked box6980_7_gram46_checked

private def box6980_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram43_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_7_gram47_run0 : Option (Grid 12) := box6980_7_gram47_run0Rows.map Grid.ofRows
private theorem box6980_7_gram47_run0_eq : (box6980_7_gram43_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_7_gram47_run0 := by decide +kernel

private theorem box6980_7_gram47_run : box6980_7_gram43_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_7_gram47_run0 :=
  box6980_7_gram47_run0_eq

def box6980_7_gram47 : Tree 12 := .close 1 0x3150
private theorem box6980_7_gram47_checked : box6980_7_gram47.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram47_run (by decide +kernel)

def box6980_7_gram43 : Tree 12 := .split 4 0x7483507284314031 3 5 (-59072304628842) box6980_7_gram44 box6980_7_gram47
private theorem box6980_7_gram43_checked : box6980_7_gram43.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram43_run box6980_7_gram43_left_eq box6980_7_gram43_right_eq box6980_7_gram44_checked box6980_7_gram47_checked

private def box6980_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram42_right.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b06274326032725132518431423140317621423021303210))).map Grid.toRows)
private def box6980_7_gram48_run0 : Option (Grid 12) := box6980_7_gram48_run0Rows.map Grid.ofRows
private theorem box6980_7_gram48_run0_eq : (box6980_7_gram42_right.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b06274326032725132518431423140317621423021303210)) = box6980_7_gram48_run0 := by decide +kernel

private def box6980_7_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram48_run0.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b062743260327251))).map Grid.toRows)
private def box6980_7_gram48_run8 : Option (Grid 12) := box6980_7_gram48_run8Rows.map Grid.ofRows
private theorem box6980_7_gram48_run8_eq : (box6980_7_gram48_run0.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b062743260327251)) = box6980_7_gram48_run8 := by decide +kernel

private def box6980_7_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram48_run8.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384))).map Grid.toRows)
private def box6980_7_gram48_run16 : Option (Grid 12) := box6980_7_gram48_run16Rows.map Grid.ofRows
private theorem box6980_7_gram48_run16_eq : (box6980_7_gram48_run8.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384)) = box6980_7_gram48_run16 := by decide +kernel

private def box6980_7_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram48_run16.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541))).map Grid.toRows)
private def box6980_7_gram48_run24 : Option (Grid 12) := box6980_7_gram48_run24Rows.map Grid.ofRows
private theorem box6980_7_gram48_run24_eq : (box6980_7_gram48_run16.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541)) = box6980_7_gram48_run24 := by decide +kernel

private def box6980_7_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram48_run24.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba42989785968593859285))).map Grid.toRows)
private def box6980_7_gram48_run32 : Option (Grid 12) := box6980_7_gram48_run32Rows.map Grid.ofRows
private theorem box6980_7_gram48_run32_eq : (box6980_7_gram48_run24.bind (run row6980Orientation.signs 8 0x439593859564935496739543974293425432927154616451534032404230542064ba42989785968593859285)) = box6980_7_gram48_run32 := by decide +kernel

private def box6980_7_gram48_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram48_run32.bind (run row6980Orientation.signs 8 0x43959385956493549673954397429342543292715461645153403240))).map Grid.toRows)
private def box6980_7_gram48_run40 : Option (Grid 12) := box6980_7_gram48_run40Rows.map Grid.ofRows
private theorem box6980_7_gram48_run40_eq : (box6980_7_gram48_run32.bind (run row6980Orientation.signs 8 0x43959385956493549673954397429342543292715461645153403240)) = box6980_7_gram48_run40 := by decide +kernel

private def box6980_7_gram48_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram48_run40.bind (run row6980Orientation.signs 6 0x439593859564935496739543))).map Grid.toRows)
private def box6980_7_gram48_run48 : Option (Grid 12) := box6980_7_gram48_run48Rows.map Grid.ofRows
private theorem box6980_7_gram48_run48_eq : (box6980_7_gram48_run40.bind (run row6980Orientation.signs 6 0x439593859564935496739543)) = box6980_7_gram48_run48 := by decide +kernel

private theorem box6980_7_gram48_run : box6980_7_gram42_right.bind (run row6980Orientation.signs 54 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b06274326032725132518431423140317621423021303210) = box6980_7_gram48_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b06274326032725132518431423140317621423021303210 box6980_7_gram48_run0_eq (run_from_eq row6980Orientation.signs 8 38 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b062743260327251 box6980_7_gram48_run8_eq (run_from_eq row6980Orientation.signs 8 30 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384 box6980_7_gram48_run16_eq (run_from_eq row6980Orientation.signs 8 22 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541 box6980_7_gram48_run24_eq (run_from_eq row6980Orientation.signs 8 14 0x439593859564935496739543974293425432927154616451534032404230542064ba42989785968593859285 box6980_7_gram48_run32_eq (run_from_eq row6980Orientation.signs 8 6 0x43959385956493549673954397429342543292715461645153403240 box6980_7_gram48_run40_eq (box6980_7_gram48_run48_eq))))))

def box6980_7_gram48 : Tree 12 := .close 54 0x439593859564935496739543974293425432927154616451534032404230542064ba4298978596859385928582755374745395435072a651a5419541543165215421b4708270213032109384a174547370639143b06274326032725132518431423140317621423021303210
private theorem box6980_7_gram48_checked : box6980_7_gram48.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram48_run (by decide +kernel)

def box6980_7_gram42 : Tree 12 := .split 30 0x325121303210b28681758673875371535371325176218270213032107251325121303210706387537153325121306052537176513251503121303210 3 4 (44205298546538) box6980_7_gram43 box6980_7_gram48
private theorem box6980_7_gram42_checked : box6980_7_gram42.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram42_run box6980_7_gram42_left_eq box6980_7_gram42_right_eq box6980_7_gram43_checked box6980_7_gram48_checked

private def box6980_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram41_right.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b5863275715272517421217050727052605272515031))).map Grid.toRows)
private def box6980_7_gram49_run0 : Option (Grid 12) := box6980_7_gram49_run0Rows.map Grid.ofRows
private theorem box6980_7_gram49_run0_eq : (box6980_7_gram41_right.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b5863275715272517421217050727052605272515031)) = box6980_7_gram49_run0 := by decide +kernel

private def box6980_7_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run0.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b58632757152))).map Grid.toRows)
private def box6980_7_gram49_run8 : Option (Grid 12) := box6980_7_gram49_run8Rows.map Grid.ofRows
private theorem box6980_7_gram49_run8_eq : (box6980_7_gram49_run0.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b58632757152)) = box6980_7_gram49_run8 := by decide +kernel

private def box6980_7_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run8.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275))).map Grid.toRows)
private def box6980_7_gram49_run16 : Option (Grid 12) := box6980_7_gram49_run16Rows.map Grid.ofRows
private theorem box6980_7_gram49_run16_eq : (box6980_7_gram49_run8.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275)) = box6980_7_gram49_run16 := by decide +kernel

private def box6980_7_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run16.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a07172512130))).map Grid.toRows)
private def box6980_7_gram49_run24 : Option (Grid 12) := box6980_7_gram49_run24Rows.map Grid.ofRows
private theorem box6980_7_gram49_run24_eq : (box6980_7_gram49_run16.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a07172512130)) = box6980_7_gram49_run24 := by decide +kernel

private def box6980_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run24.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a27082704230))).map Grid.toRows)
private def box6980_7_gram49_run32 : Option (Grid 12) := box6980_7_gram49_run32Rows.map Grid.ofRows
private theorem box6980_7_gram49_run32_eq : (box6980_7_gram49_run24.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a27082704230)) = box6980_7_gram49_run32 := by decide +kernel

private def box6980_7_gram49_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run32.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651))).map Grid.toRows)
private def box6980_7_gram49_run40 : Option (Grid 12) := box6980_7_gram49_run40Rows.map Grid.ofRows
private theorem box6980_7_gram49_run40_eq : (box6980_7_gram49_run32.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651)) = box6980_7_gram49_run40 := by decide +kernel

private def box6980_7_gram49_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run40.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a071725176217421423021305310))).map Grid.toRows)
private def box6980_7_gram49_run48 : Option (Grid 12) := box6980_7_gram49_run48Rows.map Grid.ofRows
private theorem box6980_7_gram49_run48_eq : (box6980_7_gram49_run40.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a071725176217421423021305310)) = box6980_7_gram49_run48 := by decide +kernel

private def box6980_7_gram49_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run48.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571))).map Grid.toRows)
private def box6980_7_gram49_run56 : Option (Grid 12) := box6980_7_gram49_run56Rows.map Grid.ofRows
private theorem box6980_7_gram49_run56_eq : (box6980_7_gram49_run48.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571)) = box6980_7_gram49_run56 := by decide +kernel

private def box6980_7_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run56.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a8737063))).map Grid.toRows)
private def box6980_7_gram49_run64 : Option (Grid 12) := box6980_7_gram49_run64Rows.map Grid.ofRows
private theorem box6980_7_gram49_run64_eq : (box6980_7_gram49_run56.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a8737063)) = box6980_7_gram49_run64 := by decide +kernel

private def box6980_7_gram49_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run64.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a87082704230))).map Grid.toRows)
private def box6980_7_gram49_run72 : Option (Grid 12) := box6980_7_gram49_run72Rows.map Grid.ofRows
private theorem box6980_7_gram49_run72_eq : (box6980_7_gram49_run64.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a87082704230)) = box6980_7_gram49_run72 := by decide +kernel

private def box6980_7_gram49_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run72.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a651))).map Grid.toRows)
private def box6980_7_gram49_run80 : Option (Grid 12) := box6980_7_gram49_run80Rows.map Grid.ofRows
private theorem box6980_7_gram49_run80_eq : (box6980_7_gram49_run72.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a651)) = box6980_7_gram49_run80 := by decide +kernel

private def box6980_7_gram49_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run80.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a174867370638753))).map Grid.toRows)
private def box6980_7_gram49_run88 : Option (Grid 12) := box6980_7_gram49_run88Rows.map Grid.ofRows
private theorem box6980_7_gram49_run88_eq : (box6980_7_gram49_run80.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a174867370638753)) = box6980_7_gram49_run88 := by decide +kernel

private def box6980_7_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run88.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210))).map Grid.toRows)
private def box6980_7_gram49_run96 : Option (Grid 12) := box6980_7_gram49_run96Rows.map Grid.ofRows
private theorem box6980_7_gram49_run96_eq : (box6980_7_gram49_run88.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210)) = box6980_7_gram49_run96 := by decide +kernel

private def box6980_7_gram49_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run96.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651))).map Grid.toRows)
private def box6980_7_gram49_run104 : Option (Grid 12) := box6980_7_gram49_run104Rows.map Grid.ofRows
private theorem box6980_7_gram49_run104_eq : (box6980_7_gram49_run96.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651)) = box6980_7_gram49_run104 := by decide +kernel

private def box6980_7_gram49_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run104.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a1748673))).map Grid.toRows)
private def box6980_7_gram49_run112 : Option (Grid 12) := box6980_7_gram49_run112Rows.map Grid.ofRows
private theorem box6980_7_gram49_run112_eq : (box6980_7_gram49_run104.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a1748673)) = box6980_7_gram49_run112 := by decide +kernel

private def box6980_7_gram49_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run112.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a8702130))).map Grid.toRows)
private def box6980_7_gram49_run120 : Option (Grid 12) := box6980_7_gram49_run120Rows.map Grid.ofRows
private theorem box6980_7_gram49_run120_eq : (box6980_7_gram49_run112.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a8702130)) = box6980_7_gram49_run120 := by decide +kernel

private def box6980_7_gram49_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run120.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571))).map Grid.toRows)
private def box6980_7_gram49_run128 : Option (Grid 12) := box6980_7_gram49_run128Rows.map Grid.ofRows
private theorem box6980_7_gram49_run128_eq : (box6980_7_gram49_run120.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571)) = box6980_7_gram49_run128 := by decide +kernel

private def box6980_7_gram49_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run128.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072))).map Grid.toRows)
private def box6980_7_gram49_run136 : Option (Grid 12) := box6980_7_gram49_run136Rows.map Grid.ofRows
private theorem box6980_7_gram49_run136_eq : (box6980_7_gram49_run128.bind (run row6980Orientation.signs 8 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072)) = box6980_7_gram49_run136 := by decide +kernel

private def box6980_7_gram49_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram49_run136.bind (run row6980Orientation.signs 6 0xb1a4a172b162b2a1a2717251))).map Grid.toRows)
private def box6980_7_gram49_run144 : Option (Grid 12) := box6980_7_gram49_run144Rows.map Grid.ofRows
private theorem box6980_7_gram49_run144_eq : (box6980_7_gram49_run136.bind (run row6980Orientation.signs 6 0xb1a4a172b162b2a1a2717251)) = box6980_7_gram49_run144 := by decide +kernel

private theorem box6980_7_gram49_run : box6980_7_gram41_right.bind (run row6980Orientation.signs 150 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b5863275715272517421217050727052605272515031) = box6980_7_gram49_run144 :=
  run_from_eq row6980Orientation.signs 8 142 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b5863275715272517421217050727052605272515031 box6980_7_gram49_run0_eq (run_from_eq row6980Orientation.signs 8 134 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b58632757152 box6980_7_gram49_run8_eq (run_from_eq row6980Orientation.signs 8 126 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275 box6980_7_gram49_run16_eq (run_from_eq row6980Orientation.signs 8 118 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a07172512130 box6980_7_gram49_run24_eq (run_from_eq row6980Orientation.signs 8 110 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a27082704230 box6980_7_gram49_run32_eq (run_from_eq row6980Orientation.signs 8 102 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651 box6980_7_gram49_run40_eq (run_from_eq row6980Orientation.signs 8 94 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a071725176217421423021305310 box6980_7_gram49_run48_eq (run_from_eq row6980Orientation.signs 8 86 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571 box6980_7_gram49_run56_eq (run_from_eq row6980Orientation.signs 8 78 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a8737063 box6980_7_gram49_run64_eq (run_from_eq row6980Orientation.signs 8 70 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a87082704230 box6980_7_gram49_run72_eq (run_from_eq row6980Orientation.signs 8 62 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a651 box6980_7_gram49_run80_eq (run_from_eq row6980Orientation.signs 8 54 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a174867370638753 box6980_7_gram49_run88_eq (run_from_eq row6980Orientation.signs 8 46 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210 box6980_7_gram49_run96_eq (run_from_eq row6980Orientation.signs 8 38 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651 box6980_7_gram49_run104_eq (run_from_eq row6980Orientation.signs 8 30 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a1748673 box6980_7_gram49_run112_eq (run_from_eq row6980Orientation.signs 8 22 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a8702130 box6980_7_gram49_run120_eq (run_from_eq row6980Orientation.signs 8 14 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571 box6980_7_gram49_run128_eq (run_from_eq row6980Orientation.signs 8 6 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072 box6980_7_gram49_run136_eq (box6980_7_gram49_run144_eq))))))))))))))))))

def box6980_7_gram49 : Tree 12 := .close 150 0xb1a4a172b162b2a1a2717251b470a17474a0a2b6a086b065a1725072b562b062715261527132b5a1b2a1a571a271a0714071a651652174a0a87021303210a2b6a0863275b165b1a4a17486737063a172b562715261527132a071a651725160517621652174a0a87021303210a2b6b286a0863275a17486737063875361537152615280527132a571a071a65172516051762165217421a8708270423021305310321082753275a174a873706387536153a372a072507271527132a571a271a0717251762174214230213053103210a2b6b2863275a17486737152a651a2517251762165217421a270827042302130321032757152a571a0717251213032103275a17471527251213032103275b1527152725121303210b5863275715272517421217050727052605272515031
private theorem box6980_7_gram49_checked : box6980_7_gram49.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram49_run (by decide +kernel)

def box6980_7_gram41 : Tree 12 := .split 4 0x4210643140312130 1 5 (-5875156480713) box6980_7_gram42 box6980_7_gram49
private theorem box6980_7_gram41_checked : box6980_7_gram41.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box6980_7_gram41_run box6980_7_gram41_left_eq box6980_7_gram41_right_eq box6980_7_gram42_checked box6980_7_gram49_checked

private def box6980_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram40_right.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b2867285327586735473706340317621827021303210))).map Grid.toRows)
private def box6980_7_gram50_run0 : Option (Grid 12) := box6980_7_gram50_run0Rows.map Grid.ofRows
private theorem box6980_7_gram50_run0_eq : (box6980_7_gram40_right.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b2867285327586735473706340317621827021303210)) = box6980_7_gram50_run0 := by decide +kernel

private def box6980_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram50_run0.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b28672853275))).map Grid.toRows)
private def box6980_7_gram50_run8 : Option (Grid 12) := box6980_7_gram50_run8Rows.map Grid.ofRows
private theorem box6980_7_gram50_run8_eq : (box6980_7_gram50_run0.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b28672853275)) = box6980_7_gram50_run8 := by decide +kernel

private def box6980_7_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram50_run8.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b06264514351543176216521542182706430))).map Grid.toRows)
private def box6980_7_gram50_run16 : Option (Grid 12) := box6980_7_gram50_run16Rows.map Grid.ofRows
private theorem box6980_7_gram50_run16_eq : (box6980_7_gram50_run8.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b06264514351543176216521542182706430)) = box6980_7_gram50_run16 := by decide +kernel

private def box6980_7_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram50_run16.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b062))).map Grid.toRows)
private def box6980_7_gram50_run24 : Option (Grid 12) := box6980_7_gram50_run24Rows.map Grid.ofRows
private theorem box6980_7_gram50_run24_eq : (box6980_7_gram50_run16.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b062)) = box6980_7_gram50_run24 := by decide +kernel

private def box6980_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram50_run24.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a574))).map Grid.toRows)
private def box6980_7_gram50_run32 : Option (Grid 12) := box6980_7_gram50_run32Rows.map Grid.ofRows
private theorem box6980_7_gram50_run32_eq : (box6980_7_gram50_run24.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a574)) = box6980_7_gram50_run32 := by decide +kernel

private def box6980_7_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram50_run32.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351))).map Grid.toRows)
private def box6980_7_gram50_run40 : Option (Grid 12) := box6980_7_gram50_run40Rows.map Grid.ofRows
private theorem box6980_7_gram50_run40_eq : (box6980_7_gram50_run32.bind (run row6980Orientation.signs 8 0x6541542064ba4298928582758753845395435043a6514351)) = box6980_7_gram50_run40 := by decide +kernel

private def box6980_7_gram50_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_7_gram50_run40.bind (run row6980Orientation.signs 4 0x6541542064ba4298))).map Grid.toRows)
private def box6980_7_gram50_run48 : Option (Grid 12) := box6980_7_gram50_run48Rows.map Grid.ofRows
private theorem box6980_7_gram50_run48_eq : (box6980_7_gram50_run40.bind (run row6980Orientation.signs 4 0x6541542064ba4298)) = box6980_7_gram50_run48 := by decide +kernel

private theorem box6980_7_gram50_run : box6980_7_gram40_right.bind (run row6980Orientation.signs 52 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b2867285327586735473706340317621827021303210) = box6980_7_gram50_run48 :=
  run_from_eq row6980Orientation.signs 8 44 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b2867285327586735473706340317621827021303210 box6980_7_gram50_run0_eq (run_from_eq row6980Orientation.signs 8 36 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b28672853275 box6980_7_gram50_run8_eq (run_from_eq row6980Orientation.signs 8 28 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b06264514351543176216521542182706430 box6980_7_gram50_run16_eq (run_from_eq row6980Orientation.signs 8 20 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b062 box6980_7_gram50_run24_eq (run_from_eq row6980Orientation.signs 8 12 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a574 box6980_7_gram50_run32_eq (run_from_eq row6980Orientation.signs 8 4 0x6541542064ba4298928582758753845395435043a6514351 box6980_7_gram50_run40_eq (box6980_7_gram50_run48_eq))))))

def box6980_7_gram50 : Tree 12 := .close 52 0x6541542064ba4298928582758753845395435043a6514351843140316521b470827072858265a5745374a17495645473706374535143b0626451435154317621652154218270643042302130642042103210b2867285327586735473706340317621827021303210
private theorem box6980_7_gram50_checked : box6980_7_gram50.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box6980_7_gram50_run (by decide +kernel)

def box6980_7_gram40 : Tree 12 := .split 15 0x728532758270728582707285827072858265875365218270538770638753 3 4 (67263995620296) box6980_7_gram41 box6980_7_gram50
theorem box6980_7_gram40_checked : box6980_7_gram40.checkToFrom row6980Orientation.signs (fun _ => false) box6980_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box6980_7_gram40_run box6980_7_gram40_left_eq box6980_7_gram40_right_eq box6980_7_gram41_checked box6980_7_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
