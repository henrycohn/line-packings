module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box13.Bounds

/-! # Gram checks for row 6980 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram26_right.bind (run row6980Orientation.signs 8 0x538772858163827072858673706387537653827053877285826570638753765365218270538770638753))).map Grid.toRows)
private def box6980_13_gram68_run0 : Option (Grid 12) := box6980_13_gram68_run0Rows.map Grid.ofRows
private theorem box6980_13_gram68_run0_eq : (box6980_13_gram26_right.bind (run row6980Orientation.signs 8 0x538772858163827072858673706387537653827053877285826570638753765365218270538770638753)) = box6980_13_gram68_run0 := by decide +kernel

private def box6980_13_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram68_run0.bind (run row6980Orientation.signs 8 0x5387728581638270728586737063875376538270538772858265))).map Grid.toRows)
private def box6980_13_gram68_run8 : Option (Grid 12) := box6980_13_gram68_run8Rows.map Grid.ofRows
private theorem box6980_13_gram68_run8_eq : (box6980_13_gram68_run0.bind (run row6980Orientation.signs 8 0x5387728581638270728586737063875376538270538772858265)) = box6980_13_gram68_run8 := by decide +kernel

private def box6980_13_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram68_run8.bind (run row6980Orientation.signs 5 0x53877285816382707285))).map Grid.toRows)
private def box6980_13_gram68_run16 : Option (Grid 12) := box6980_13_gram68_run16Rows.map Grid.ofRows
private theorem box6980_13_gram68_run16_eq : (box6980_13_gram68_run8.bind (run row6980Orientation.signs 5 0x53877285816382707285)) = box6980_13_gram68_run16 := by decide +kernel

private theorem box6980_13_gram68_run : box6980_13_gram26_right.bind (run row6980Orientation.signs 21 0x538772858163827072858673706387537653827053877285826570638753765365218270538770638753) = box6980_13_gram68_run16 :=
  run_from_eq row6980Orientation.signs 8 13 0x538772858163827072858673706387537653827053877285826570638753765365218270538770638753 box6980_13_gram68_run0_eq (run_from_eq row6980Orientation.signs 8 5 0x5387728581638270728586737063875376538270538772858265 box6980_13_gram68_run8_eq (box6980_13_gram68_run16_eq))

private def box6980_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram68_run16 0 0 3 4 (70811856537165) false).map Grid.toRows)
private def box6980_13_gram68_left : Option (Grid 12) := box6980_13_gram68_leftRows.map Grid.ofRows
private theorem box6980_13_gram68_left_eq : splitChild? row6980Orientation.signs box6980_13_gram68_run16 0 0 3 4 (70811856537165) false = box6980_13_gram68_left := by decide +kernel

private def box6980_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram68_run16 0 0 3 4 (70811856537165) true).map Grid.toRows)
private def box6980_13_gram68_right : Option (Grid 12) := box6980_13_gram68_rightRows.map Grid.ofRows
private theorem box6980_13_gram68_right_eq : splitChild? row6980Orientation.signs box6980_13_gram68_run16 0 0 3 4 (70811856537165) true = box6980_13_gram68_right := by decide +kernel

private def box6980_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram68_left.bind (run row6980Orientation.signs 4 0x7063765321704210))).map Grid.toRows)
private def box6980_13_gram69_run0 : Option (Grid 12) := box6980_13_gram69_run0Rows.map Grid.ofRows
private theorem box6980_13_gram69_run0_eq : (box6980_13_gram68_left.bind (run row6980Orientation.signs 4 0x7063765321704210)) = box6980_13_gram69_run0 := by decide +kernel

private theorem box6980_13_gram69_run : box6980_13_gram68_left.bind (run row6980Orientation.signs 4 0x7063765321704210) = box6980_13_gram69_run0 :=
  box6980_13_gram69_run0_eq

private def box6980_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram69_run0 0 0 1 5 (-3537336555419) false).map Grid.toRows)
private def box6980_13_gram69_left : Option (Grid 12) := box6980_13_gram69_leftRows.map Grid.ofRows
private theorem box6980_13_gram69_left_eq : splitChild? row6980Orientation.signs box6980_13_gram69_run0 0 0 1 5 (-3537336555419) false = box6980_13_gram69_left := by decide +kernel

private def box6980_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram69_run0 0 0 1 5 (-3537336555419) true).map Grid.toRows)
private def box6980_13_gram69_right : Option (Grid 12) := box6980_13_gram69_rightRows.map Grid.ofRows
private theorem box6980_13_gram69_right_eq : splitChild? row6980Orientation.signs box6980_13_gram69_run0 0 0 1 5 (-3537336555419) true = box6980_13_gram69_right := by decide +kernel

private def box6980_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram69_left.bind (run row6980Orientation.signs 8 0xb062b2866083867370637651652182702170815371537251))).map Grid.toRows)
private def box6980_13_gram70_run0 : Option (Grid 12) := box6980_13_gram70_run0Rows.map Grid.ofRows
private theorem box6980_13_gram70_run0_eq : (box6980_13_gram69_left.bind (run row6980Orientation.signs 8 0xb062b2866083867370637651652182702170815371537251)) = box6980_13_gram70_run0 := by decide +kernel

private def box6980_13_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram70_run0.bind (run row6980Orientation.signs 4 0xb062b28660838673))).map Grid.toRows)
private def box6980_13_gram70_run8 : Option (Grid 12) := box6980_13_gram70_run8Rows.map Grid.ofRows
private theorem box6980_13_gram70_run8_eq : (box6980_13_gram70_run0.bind (run row6980Orientation.signs 4 0xb062b28660838673)) = box6980_13_gram70_run8 := by decide +kernel

private theorem box6980_13_gram70_run : box6980_13_gram69_left.bind (run row6980Orientation.signs 12 0xb062b2866083867370637651652182702170815371537251) = box6980_13_gram70_run8 :=
  run_from_eq row6980Orientation.signs 8 4 0xb062b2866083867370637651652182702170815371537251 box6980_13_gram70_run0_eq (box6980_13_gram70_run8_eq)

private def box6980_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram70_run8 0 0 3 4 (49247074319746) false).map Grid.toRows)
private def box6980_13_gram70_left : Option (Grid 12) := box6980_13_gram70_leftRows.map Grid.ofRows
private theorem box6980_13_gram70_left_eq : splitChild? row6980Orientation.signs box6980_13_gram70_run8 0 0 3 4 (49247074319746) false = box6980_13_gram70_left := by decide +kernel

private def box6980_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram70_run8 0 0 3 4 (49247074319746) true).map Grid.toRows)
private def box6980_13_gram70_right : Option (Grid 12) := box6980_13_gram70_rightRows.map Grid.ofRows
private theorem box6980_13_gram70_right_eq : splitChild? row6980Orientation.signs box6980_13_gram70_run8 0 0 3 4 (49247074319746) true = box6980_13_gram70_right := by decide +kernel

private def box6980_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram70_left.bind (run row6980Orientation.signs 2 0x91434031))).map Grid.toRows)
private def box6980_13_gram71_run0 : Option (Grid 12) := box6980_13_gram71_run0Rows.map Grid.ofRows
private theorem box6980_13_gram71_run0_eq : (box6980_13_gram70_left.bind (run row6980Orientation.signs 2 0x91434031)) = box6980_13_gram71_run0 := by decide +kernel

private theorem box6980_13_gram71_run : box6980_13_gram70_left.bind (run row6980Orientation.signs 2 0x91434031) = box6980_13_gram71_run0 :=
  box6980_13_gram71_run0_eq

private def box6980_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram71_run0 0 0 1 5 (-18524354392641) false).map Grid.toRows)
private def box6980_13_gram71_left : Option (Grid 12) := box6980_13_gram71_leftRows.map Grid.ofRows
private theorem box6980_13_gram71_left_eq : splitChild? row6980Orientation.signs box6980_13_gram71_run0 0 0 1 5 (-18524354392641) false = box6980_13_gram71_left := by decide +kernel

private def box6980_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram71_run0 0 0 1 5 (-18524354392641) true).map Grid.toRows)
private def box6980_13_gram71_right : Option (Grid 12) := box6980_13_gram71_rightRows.map Grid.ofRows
private theorem box6980_13_gram71_right_eq : splitChild? row6980Orientation.signs box6980_13_gram71_run0 0 0 1 5 (-18524354392641) true = box6980_13_gram71_right := by decide +kernel

private def box6980_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram71_left.bind (run row6980Orientation.signs 8 0x50727251325121707153705260525031))).map Grid.toRows)
private def box6980_13_gram72_run0 : Option (Grid 12) := box6980_13_gram72_run0Rows.map Grid.ofRows
private theorem box6980_13_gram72_run0_eq : (box6980_13_gram71_left.bind (run row6980Orientation.signs 8 0x50727251325121707153705260525031)) = box6980_13_gram72_run0 := by decide +kernel

private theorem box6980_13_gram72_run : box6980_13_gram71_left.bind (run row6980Orientation.signs 8 0x50727251325121707153705260525031) = box6980_13_gram72_run0 :=
  box6980_13_gram72_run0_eq

private def box6980_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram72_run0 0 0 3 5 (-66471299407990) false).map Grid.toRows)
private def box6980_13_gram72_left : Option (Grid 12) := box6980_13_gram72_leftRows.map Grid.ofRows
private theorem box6980_13_gram72_left_eq : splitChild? row6980Orientation.signs box6980_13_gram72_run0 0 0 3 5 (-66471299407990) false = box6980_13_gram72_left := by decide +kernel

private def box6980_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram72_run0 0 0 3 5 (-66471299407990) true).map Grid.toRows)
private def box6980_13_gram72_right : Option (Grid 12) := box6980_13_gram72_rightRows.map Grid.ofRows
private theorem box6980_13_gram72_right_eq : splitChild? row6980Orientation.signs box6980_13_gram72_run0 0 0 3 5 (-66471299407990) true = box6980_13_gram72_right := by decide +kernel

private def box6980_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram72_left.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b5868275867360737063875376538153715361533251652121303210))).map Grid.toRows)
private def box6980_13_gram73_run0 : Option (Grid 12) := box6980_13_gram73_run0Rows.map Grid.ofRows
private theorem box6980_13_gram73_run0_eq : (box6980_13_gram72_left.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b5868275867360737063875376538153715361533251652121303210)) = box6980_13_gram73_run0 := by decide +kernel

private def box6980_13_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_run0.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b58682758673607370638753))).map Grid.toRows)
private def box6980_13_gram73_run8 : Option (Grid 12) := box6980_13_gram73_run8Rows.map Grid.ofRows
private theorem box6980_13_gram73_run8_eq : (box6980_13_gram73_run0.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b58682758673607370638753)) = box6980_13_gram73_run8 := by decide +kernel

private def box6980_13_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_run8.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b1529381725132518031652174214230))).map Grid.toRows)
private def box6980_13_gram73_run16 : Option (Grid 12) := box6980_13_gram73_run16Rows.map Grid.ofRows
private theorem box6980_13_gram73_run16_eq : (box6980_13_gram73_run8.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b1529381725132518031652174214230)) = box6980_13_gram73_run16 := by decide +kernel

private def box6980_13_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_run16.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143))).map Grid.toRows)
private def box6980_13_gram73_run24 : Option (Grid 12) := box6980_13_gram73_run24Rows.map Grid.ofRows
private theorem box6980_13_gram73_run24_eq : (box6980_13_gram73_run16.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143)) = box6980_13_gram73_run24 := by decide +kernel

private def box6980_13_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_run24.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a07172513251))).map Grid.toRows)
private def box6980_13_gram73_run32 : Option (Grid 12) := box6980_13_gram73_run32Rows.map Grid.ofRows
private theorem box6980_13_gram73_run32_eq : (box6980_13_gram73_run24.bind (run row6980Orientation.signs 8 0xb376765361539143b562b1626521a2702170b28661539381a07172513251)) = box6980_13_gram73_run32 := by decide +kernel

private def box6980_13_gram73_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_run32.bind (run row6980Orientation.signs 7 0xb376765361539143b562b1626521))).map Grid.toRows)
private def box6980_13_gram73_run40 : Option (Grid 12) := box6980_13_gram73_run40Rows.map Grid.ofRows
private theorem box6980_13_gram73_run40_eq : (box6980_13_gram73_run32.bind (run row6980Orientation.signs 7 0xb376765361539143b562b1626521)) = box6980_13_gram73_run40 := by decide +kernel

private theorem box6980_13_gram73_run : box6980_13_gram72_left.bind (run row6980Orientation.signs 47 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b5868275867360737063875376538153715361533251652121303210) = box6980_13_gram73_run40 :=
  run_from_eq row6980Orientation.signs 8 39 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b5868275867360737063875376538153715361533251652121303210 box6980_13_gram73_run0_eq (run_from_eq row6980Orientation.signs 8 31 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b58682758673607370638753 box6980_13_gram73_run8_eq (run_from_eq row6980Orientation.signs 8 23 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b1529381725132518031652174214230 box6980_13_gram73_run16_eq (run_from_eq row6980Orientation.signs 8 15 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143 box6980_13_gram73_run24_eq (run_from_eq row6980Orientation.signs 8 7 0xb376765361539143b562b1626521a2702170b28661539381a07172513251 box6980_13_gram73_run32_eq (box6980_13_gram73_run40_eq)))))

private def box6980_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram73_run40 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram73_left : Option (Grid 12) := box6980_13_gram73_leftRows.map Grid.ofRows
private theorem box6980_13_gram73_left_eq : splitChild? row6980Orientation.signs box6980_13_gram73_run40 0 0 3 4 (38464683211037) false = box6980_13_gram73_left := by decide +kernel

private def box6980_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram73_run40 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram73_right : Option (Grid 12) := box6980_13_gram73_rightRows.map Grid.ofRows
private theorem box6980_13_gram73_right_eq : splitChild? row6980Orientation.signs box6980_13_gram73_run40 0 0 3 4 (38464683211037) true = box6980_13_gram73_right := by decide +kernel

private def box6980_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_left.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a0717421542142704230a174743154314031))).map Grid.toRows)
private def box6980_13_gram74_run0 : Option (Grid 12) := box6980_13_gram74_run0Rows.map Grid.ofRows
private theorem box6980_13_gram74_run0_eq : (box6980_13_gram73_left.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a0717421542142704230a174743154314031)) = box6980_13_gram74_run0 := by decide +kernel

private def box6980_13_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram74_run0.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a071))).map Grid.toRows)
private def box6980_13_gram74_run8 : Option (Grid 12) := box6980_13_gram74_run8Rows.map Grid.ofRows
private theorem box6980_13_gram74_run8_eq : (box6980_13_gram74_run0.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a071)) = box6980_13_gram74_run8 := by decide +kernel

private def box6980_13_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram74_run8.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174))).map Grid.toRows)
private def box6980_13_gram74_run16 : Option (Grid 12) := box6980_13_gram74_run16Rows.map Grid.ofRows
private theorem box6980_13_gram74_run16_eq : (box6980_13_gram74_run8.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174)) = box6980_13_gram74_run16 := by decide +kernel

private def box6980_13_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram74_run16.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a570))).map Grid.toRows)
private def box6980_13_gram74_run24 : Option (Grid 12) := box6980_13_gram74_run24Rows.map Grid.ofRows
private theorem box6980_13_gram74_run24_eq : (box6980_13_gram74_run16.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a570)) = box6980_13_gram74_run24 := by decide +kernel

private def box6980_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram74_run24.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a651))).map Grid.toRows)
private def box6980_13_gram74_run32 : Option (Grid 12) := box6980_13_gram74_run32Rows.map Grid.ofRows
private theorem box6980_13_gram74_run32_eq : (box6980_13_gram74_run24.bind (run row6980Orientation.signs 8 0xba646473764374a2b462a642b2a1a271a2614261a651)) = box6980_13_gram74_run32 := by decide +kernel

private def box6980_13_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram74_run32.bind (run row6980Orientation.signs 3 0xba6464737643))).map Grid.toRows)
private def box6980_13_gram74_run40 : Option (Grid 12) := box6980_13_gram74_run40Rows.map Grid.ofRows
private theorem box6980_13_gram74_run40_eq : (box6980_13_gram74_run32.bind (run row6980Orientation.signs 3 0xba6464737643)) = box6980_13_gram74_run40 := by decide +kernel

private theorem box6980_13_gram74_run : box6980_13_gram73_left.bind (run row6980Orientation.signs 43 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a0717421542142704230a174743154314031) = box6980_13_gram74_run40 :=
  run_from_eq row6980Orientation.signs 8 35 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a0717421542142704230a174743154314031 box6980_13_gram74_run0_eq (run_from_eq row6980Orientation.signs 8 27 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a071 box6980_13_gram74_run8_eq (run_from_eq row6980Orientation.signs 8 19 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174 box6980_13_gram74_run16_eq (run_from_eq row6980Orientation.signs 8 11 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a570 box6980_13_gram74_run24_eq (run_from_eq row6980Orientation.signs 8 3 0xba646473764374a2b462a642b2a1a271a2614261a651 box6980_13_gram74_run32_eq (box6980_13_gram74_run40_eq)))))

def box6980_13_gram74 : Tree 12 := .close 43 0xba646473764374a2b462a642b2a1a271a2614261a65164bab465b194a15454634263a651a57064baa086a571a651b451a870b1a4a174a87364539143a372b432a571a271a0717421542142704230a174743154314031
private theorem box6980_13_gram74_checked : box6980_13_gram74.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram74_run (by decide +kernel)

private def box6980_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram73_right.bind (run row6980Orientation.signs 8 0x6541542164b9429896859285b461645195418431543154214230))).map Grid.toRows)
private def box6980_13_gram75_run0 : Option (Grid 12) := box6980_13_gram75_run0Rows.map Grid.ofRows
private theorem box6980_13_gram75_run0_eq : (box6980_13_gram73_right.bind (run row6980Orientation.signs 8 0x6541542164b9429896859285b461645195418431543154214230)) = box6980_13_gram75_run0 := by decide +kernel

private def box6980_13_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram75_run0.bind (run row6980Orientation.signs 5 0x6541542164b942989685))).map Grid.toRows)
private def box6980_13_gram75_run8 : Option (Grid 12) := box6980_13_gram75_run8Rows.map Grid.ofRows
private theorem box6980_13_gram75_run8_eq : (box6980_13_gram75_run0.bind (run row6980Orientation.signs 5 0x6541542164b942989685)) = box6980_13_gram75_run8 := by decide +kernel

private theorem box6980_13_gram75_run : box6980_13_gram73_right.bind (run row6980Orientation.signs 13 0x6541542164b9429896859285b461645195418431543154214230) = box6980_13_gram75_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x6541542164b9429896859285b461645195418431543154214230 box6980_13_gram75_run0_eq (box6980_13_gram75_run8_eq)

def box6980_13_gram75 : Tree 12 := .close 13 0x6541542164b9429896859285b461645195418431543154214230
private theorem box6980_13_gram75_checked : box6980_13_gram75.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram75_run (by decide +kernel)

def box6980_13_gram73 : Tree 12 := .split 47 0xb376765361539143b562b1626521a2702170b28661539381a0717251325165217421827021704230a17461539143b152938172513251803165217421423021303210b5868275867360737063875376538153715361533251652121303210 3 4 (38464683211037) box6980_13_gram74 box6980_13_gram75
private theorem box6980_13_gram73_checked : box6980_13_gram73.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram73_run box6980_13_gram73_left_eq box6980_13_gram73_right_eq box6980_13_gram74_checked box6980_13_gram75_checked

private def box6980_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram72_right.bind (run row6980Orientation.signs 1 0x3150))).map Grid.toRows)
private def box6980_13_gram76_run0 : Option (Grid 12) := box6980_13_gram76_run0Rows.map Grid.ofRows
private theorem box6980_13_gram76_run0_eq : (box6980_13_gram72_right.bind (run row6980Orientation.signs 1 0x3150)) = box6980_13_gram76_run0 := by decide +kernel

private theorem box6980_13_gram76_run : box6980_13_gram72_right.bind (run row6980Orientation.signs 1 0x3150) = box6980_13_gram76_run0 :=
  box6980_13_gram76_run0_eq

def box6980_13_gram76 : Tree 12 := .close 1 0x3150
private theorem box6980_13_gram76_checked : box6980_13_gram76.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram76_run (by decide +kernel)

def box6980_13_gram72 : Tree 12 := .split 8 0x50727251325121707153705260525031 3 5 (-66471299407990) box6980_13_gram73 box6980_13_gram76
private theorem box6980_13_gram72_checked : box6980_13_gram72.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram71_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram72_run box6980_13_gram72_left_eq box6980_13_gram72_right_eq box6980_13_gram73_checked box6980_13_gram76_checked

private def box6980_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram71_right.bind (run row6980Orientation.signs 8 0x3275b1655072b56272516521217081537153615353105072b15272512170b5867052605272515031))).map Grid.toRows)
private def box6980_13_gram77_run0 : Option (Grid 12) := box6980_13_gram77_run0Rows.map Grid.ofRows
private theorem box6980_13_gram77_run0_eq : (box6980_13_gram71_right.bind (run row6980Orientation.signs 8 0x3275b1655072b56272516521217081537153615353105072b15272512170b5867052605272515031)) = box6980_13_gram77_run0 := by decide +kernel

private def box6980_13_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram77_run0.bind (run row6980Orientation.signs 8 0x3275b1655072b56272516521217081537153615353105072))).map Grid.toRows)
private def box6980_13_gram77_run8 : Option (Grid 12) := box6980_13_gram77_run8Rows.map Grid.ofRows
private theorem box6980_13_gram77_run8_eq : (box6980_13_gram77_run0.bind (run row6980Orientation.signs 8 0x3275b1655072b56272516521217081537153615353105072)) = box6980_13_gram77_run8 := by decide +kernel

private def box6980_13_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram77_run8.bind (run row6980Orientation.signs 4 0x3275b1655072b562))).map Grid.toRows)
private def box6980_13_gram77_run16 : Option (Grid 12) := box6980_13_gram77_run16Rows.map Grid.ofRows
private theorem box6980_13_gram77_run16_eq : (box6980_13_gram77_run8.bind (run row6980Orientation.signs 4 0x3275b1655072b562)) = box6980_13_gram77_run16 := by decide +kernel

private theorem box6980_13_gram77_run : box6980_13_gram71_right.bind (run row6980Orientation.signs 20 0x3275b1655072b56272516521217081537153615353105072b15272512170b5867052605272515031) = box6980_13_gram77_run16 :=
  run_from_eq row6980Orientation.signs 8 12 0x3275b1655072b56272516521217081537153615353105072b15272512170b5867052605272515031 box6980_13_gram77_run0_eq (run_from_eq row6980Orientation.signs 8 4 0x3275b1655072b56272516521217081537153615353105072 box6980_13_gram77_run8_eq (box6980_13_gram77_run16_eq))

private def box6980_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram77_run16 0 0 3 4 (38464683211037) false).map Grid.toRows)
private def box6980_13_gram77_left : Option (Grid 12) := box6980_13_gram77_leftRows.map Grid.ofRows
private theorem box6980_13_gram77_left_eq : splitChild? row6980Orientation.signs box6980_13_gram77_run16 0 0 3 4 (38464683211037) false = box6980_13_gram77_left := by decide +kernel

private def box6980_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram77_run16 0 0 3 4 (38464683211037) true).map Grid.toRows)
private def box6980_13_gram77_right : Option (Grid 12) := box6980_13_gram77_rightRows.map Grid.ofRows
private theorem box6980_13_gram77_right_eq : splitChild? row6980Orientation.signs box6980_13_gram77_run16 0 0 3 4 (38464683211037) true = box6980_13_gram77_right := by decide +kernel

private def box6980_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram77_left.bind (run row6980Orientation.signs 8 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b586867387537653715361539143715272519341403121705310))).map Grid.toRows)
private def box6980_13_gram78_run0 : Option (Grid 12) := box6980_13_gram78_run0Rows.map Grid.ofRows
private theorem box6980_13_gram78_run0_eq : (box6980_13_gram77_left.bind (run row6980Orientation.signs 8 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b586867387537653715361539143715272519341403121705310)) = box6980_13_gram78_run0 := by decide +kernel

private def box6980_13_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram78_run0.bind (run row6980Orientation.signs 8 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b5868673875376537153))).map Grid.toRows)
private def box6980_13_gram78_run8 : Option (Grid 12) := box6980_13_gram78_run8Rows.map Grid.ofRows
private theorem box6980_13_gram78_run8_eq : (box6980_13_gram78_run0.bind (run row6980Orientation.signs 8 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b5868673875376537153)) = box6980_13_gram78_run8 := by decide +kernel

private def box6980_13_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram78_run8.bind (run row6980Orientation.signs 8 0xb5627152a5718270217042303275b1a4a174715272517431652174212170))).map Grid.toRows)
private def box6980_13_gram78_run16 : Option (Grid 12) := box6980_13_gram78_run16Rows.map Grid.ofRows
private theorem box6980_13_gram78_run16_eq : (box6980_13_gram78_run8.bind (run row6980Orientation.signs 8 0xb5627152a5718270217042303275b1a4a174715272517431652174212170)) = box6980_13_gram78_run16 := by decide +kernel

private def box6980_13_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram78_run16.bind (run row6980Orientation.signs 7 0xb5627152a5718270217042303275))).map Grid.toRows)
private def box6980_13_gram78_run24 : Option (Grid 12) := box6980_13_gram78_run24Rows.map Grid.ofRows
private theorem box6980_13_gram78_run24_eq : (box6980_13_gram78_run16.bind (run row6980Orientation.signs 7 0xb5627152a5718270217042303275)) = box6980_13_gram78_run24 := by decide +kernel

private theorem box6980_13_gram78_run : box6980_13_gram77_left.bind (run row6980Orientation.signs 31 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b586867387537653715361539143715272519341403121705310) = box6980_13_gram78_run24 :=
  run_from_eq row6980Orientation.signs 8 23 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b586867387537653715361539143715272519341403121705310 box6980_13_gram78_run0_eq (run_from_eq row6980Orientation.signs 8 15 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b5868673875376537153 box6980_13_gram78_run8_eq (run_from_eq row6980Orientation.signs 8 7 0xb5627152a5718270217042303275b1a4a174715272517431652174212170 box6980_13_gram78_run16_eq (box6980_13_gram78_run24_eq)))

private def box6980_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram78_run24 0 0 3 5 (-70176097474471) false).map Grid.toRows)
private def box6980_13_gram78_left : Option (Grid 12) := box6980_13_gram78_leftRows.map Grid.ofRows
private theorem box6980_13_gram78_left_eq : splitChild? row6980Orientation.signs box6980_13_gram78_run24 0 0 3 5 (-70176097474471) false = box6980_13_gram78_left := by decide +kernel

private def box6980_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram78_run24 0 0 3 5 (-70176097474471) true).map Grid.toRows)
private def box6980_13_gram78_right : Option (Grid 12) := box6980_13_gram78_rightRows.map Grid.ofRows
private theorem box6980_13_gram78_right_eq : splitChild? row6980Orientation.signs box6980_13_gram78_run24 0 0 3 5 (-70176097474471) true = box6980_13_gram78_right := by decide +kernel

private def box6980_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram78_left.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174867370638753765371536153b3515431))).map Grid.toRows)
private def box6980_13_gram79_run0 : Option (Grid 12) := box6980_13_gram79_run0Rows.map Grid.ofRows
private theorem box6980_13_gram79_run0_eq : (box6980_13_gram78_left.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174867370638753765371536153b3515431)) = box6980_13_gram79_run0 := by decide +kernel

private def box6980_13_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram79_run0.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174))).map Grid.toRows)
private def box6980_13_gram79_run8 : Option (Grid 12) := box6980_13_gram79_run8Rows.map Grid.ofRows
private theorem box6980_13_gram79_run8_eq : (box6980_13_gram79_run0.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174)) = box6980_13_gram79_run8 := by decide +kernel

private def box6980_13_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram79_run8.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a65164517251))).map Grid.toRows)
private def box6980_13_gram79_run16 : Option (Grid 12) := box6980_13_gram79_run16Rows.map Grid.ofRows
private theorem box6980_13_gram79_run16_eq : (box6980_13_gram79_run8.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a65164517251)) = box6980_13_gram79_run16 := by decide +kernel

private def box6980_13_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram79_run16.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b194))).map Grid.toRows)
private def box6980_13_gram79_run24 : Option (Grid 12) := box6980_13_gram79_run24Rows.map Grid.ofRows
private theorem box6980_13_gram79_run24_eq : (box6980_13_gram79_run16.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b194)) = box6980_13_gram79_run24 := by decide +kernel

private def box6980_13_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram79_run24.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b2512170))).map Grid.toRows)
private def box6980_13_gram79_run32 : Option (Grid 12) := box6980_13_gram79_run32Rows.map Grid.ofRows
private theorem box6980_13_gram79_run32_eq : (box6980_13_gram79_run24.bind (run row6980Orientation.signs 8 0xb561b521b194b243b462b432b2512170)) = box6980_13_gram79_run32 := by decide +kernel

private theorem box6980_13_gram79_run : box6980_13_gram78_left.bind (run row6980Orientation.signs 40 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174867370638753765371536153b3515431) = box6980_13_gram79_run32 :=
  run_from_eq row6980Orientation.signs 8 32 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174867370638753765371536153b3515431 box6980_13_gram79_run0_eq (run_from_eq row6980Orientation.signs 8 24 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174 box6980_13_gram79_run8_eq (run_from_eq row6980Orientation.signs 8 16 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a65164517251 box6980_13_gram79_run16_eq (run_from_eq row6980Orientation.signs 8 8 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b194 box6980_13_gram79_run24_eq (box6980_13_gram79_run32_eq))))

def box6980_13_gram79 : Tree 12 := .close 40 0xb561b521b194b243b462b432b25121704230321064bab4763275b365b165b1947653b543b5627152b432a6516451725165217421542142702170b286b365a174867370638753765371536153b3515431
private theorem box6980_13_gram79_checked : box6980_13_gram79.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram79_run (by decide +kernel)

private def box6980_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram78_right.bind (run row6980Orientation.signs 1 0x5130))).map Grid.toRows)
private def box6980_13_gram80_run0 : Option (Grid 12) := box6980_13_gram80_run0Rows.map Grid.ofRows
private theorem box6980_13_gram80_run0_eq : (box6980_13_gram78_right.bind (run row6980Orientation.signs 1 0x5130)) = box6980_13_gram80_run0 := by decide +kernel

private theorem box6980_13_gram80_run : box6980_13_gram78_right.bind (run row6980Orientation.signs 1 0x5130) = box6980_13_gram80_run0 :=
  box6980_13_gram80_run0_eq

def box6980_13_gram80 : Tree 12 := .close 1 0x5130
private theorem box6980_13_gram80_checked : box6980_13_gram80.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram80_run (by decide +kernel)

def box6980_13_gram78 : Tree 12 := .split 31 0xb5627152a5718270217042303275b1a4a174715272517431652174212170643042303210b586867387537653715361539143715272519341403121705310 3 5 (-70176097474471) box6980_13_gram79 box6980_13_gram80
private theorem box6980_13_gram78_checked : box6980_13_gram78.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram78_run box6980_13_gram78_left_eq box6980_13_gram78_right_eq box6980_13_gram79_checked box6980_13_gram80_checked

private def box6980_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram77_right.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b461645160519541843154314031652154218270217042305310))).map Grid.toRows)
private def box6980_13_gram81_run0 : Option (Grid 12) := box6980_13_gram81_run0Rows.map Grid.ofRows
private theorem box6980_13_gram81_run0_eq : (box6980_13_gram77_right.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b461645160519541843154314031652154218270217042305310)) = box6980_13_gram81_run0 := by decide +kernel

private def box6980_13_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram81_run0.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b4616451605195418431))).map Grid.toRows)
private def box6980_13_gram81_run8 : Option (Grid 12) := box6980_13_gram81_run8Rows.map Grid.ofRows
private theorem box6980_13_gram81_run8_eq : (box6980_13_gram81_run0.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b4616451605195418431)) = box6980_13_gram81_run8 := by decide +kernel

private def box6980_13_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram81_run8.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275))).map Grid.toRows)
private def box6980_13_gram81_run16 : Option (Grid 12) := box6980_13_gram81_run16Rows.map Grid.ofRows
private theorem box6980_13_gram81_run16_eq : (box6980_13_gram81_run8.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275)) = box6980_13_gram81_run16 := by decide +kernel

private def box6980_13_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram81_run16.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b47064304230))).map Grid.toRows)
private def box6980_13_gram81_run24 : Option (Grid 12) := box6980_13_gram81_run24Rows.map Grid.ofRows
private theorem box6980_13_gram81_run24_eq : (box6980_13_gram81_run16.bind (run row6980Orientation.signs 8 0x21b6b265b194b56454639172b462b47064304230)) = box6980_13_gram81_run24 := by decide +kernel

private def box6980_13_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram81_run24.bind (run row6980Orientation.signs 2 0x21b6b265))).map Grid.toRows)
private def box6980_13_gram81_run32 : Option (Grid 12) := box6980_13_gram81_run32Rows.map Grid.ofRows
private theorem box6980_13_gram81_run32_eq : (box6980_13_gram81_run24.bind (run row6980Orientation.signs 2 0x21b6b265)) = box6980_13_gram81_run32 := by decide +kernel

private theorem box6980_13_gram81_run : box6980_13_gram77_right.bind (run row6980Orientation.signs 34 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b461645160519541843154314031652154218270217042305310) = box6980_13_gram81_run32 :=
  run_from_eq row6980Orientation.signs 8 26 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b461645160519541843154314031652154218270217042305310 box6980_13_gram81_run0_eq (run_from_eq row6980Orientation.signs 8 18 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b4616451605195418431 box6980_13_gram81_run8_eq (run_from_eq row6980Orientation.signs 8 10 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275 box6980_13_gram81_run16_eq (run_from_eq row6980Orientation.signs 8 2 0x21b6b265b194b56454639172b462b47064304230 box6980_13_gram81_run24_eq (box6980_13_gram81_run32_eq))))

def box6980_13_gram81 : Tree 12 := .close 34 0x21b6b265b194b56454639172b462b4706430423064b9b5984298b2869785968592858275867376537453b461645160519541843154314031652154218270217042305310
private theorem box6980_13_gram81_checked : box6980_13_gram81.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram81_run (by decide +kernel)

def box6980_13_gram77 : Tree 12 := .split 20 0x3275b1655072b56272516521217081537153615353105072b15272512170b5867052605272515031 3 4 (38464683211037) box6980_13_gram78 box6980_13_gram81
private theorem box6980_13_gram77_checked : box6980_13_gram77.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram71_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram77_run box6980_13_gram77_left_eq box6980_13_gram77_right_eq box6980_13_gram78_checked box6980_13_gram81_checked

def box6980_13_gram71 : Tree 12 := .split 2 0x91434031 1 5 (-18524354392641) box6980_13_gram72 box6980_13_gram77
private theorem box6980_13_gram71_checked : box6980_13_gram71.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram71_run box6980_13_gram71_left_eq box6980_13_gram71_right_eq box6980_13_gram72_checked box6980_13_gram77_checked

private def box6980_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram70_right.bind (run row6980Orientation.signs 8 0x654164baa651b470a574a1747453543164305483547384314031))).map Grid.toRows)
private def box6980_13_gram82_run0 : Option (Grid 12) := box6980_13_gram82_run0Rows.map Grid.ofRows
private theorem box6980_13_gram82_run0_eq : (box6980_13_gram70_right.bind (run row6980Orientation.signs 8 0x654164baa651b470a574a1747453543164305483547384314031)) = box6980_13_gram82_run0 := by decide +kernel

private def box6980_13_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram82_run0.bind (run row6980Orientation.signs 5 0x654164baa651b470a574))).map Grid.toRows)
private def box6980_13_gram82_run8 : Option (Grid 12) := box6980_13_gram82_run8Rows.map Grid.ofRows
private theorem box6980_13_gram82_run8_eq : (box6980_13_gram82_run0.bind (run row6980Orientation.signs 5 0x654164baa651b470a574)) = box6980_13_gram82_run8 := by decide +kernel

private theorem box6980_13_gram82_run : box6980_13_gram70_right.bind (run row6980Orientation.signs 13 0x654164baa651b470a574a1747453543164305483547384314031) = box6980_13_gram82_run8 :=
  run_from_eq row6980Orientation.signs 8 5 0x654164baa651b470a574a1747453543164305483547384314031 box6980_13_gram82_run0_eq (box6980_13_gram82_run8_eq)

def box6980_13_gram82 : Tree 12 := .close 13 0x654164baa651b470a574a1747453543164305483547384314031
private theorem box6980_13_gram82_checked : box6980_13_gram82.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram82_run (by decide +kernel)

def box6980_13_gram70 : Tree 12 := .split 12 0xb062b2866083867370637651652182702170815371537251 3 4 (49247074319746) box6980_13_gram71 box6980_13_gram82
private theorem box6980_13_gram70_checked : box6980_13_gram70.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram70_run box6980_13_gram70_left_eq box6980_13_gram70_right_eq box6980_13_gram71_checked box6980_13_gram82_checked

private def box6980_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram69_right.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b58686737063765350727152725121705310507272515031))).map Grid.toRows)
private def box6980_13_gram83_run0 : Option (Grid 12) := box6980_13_gram83_run0Rows.map Grid.ofRows
private theorem box6980_13_gram83_run0_eq : (box6980_13_gram69_right.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b58686737063765350727152725121705310507272515031)) = box6980_13_gram83_run0 := by decide +kernel

private def box6980_13_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run0.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b586867370637653))).map Grid.toRows)
private def box6980_13_gram83_run8 : Option (Grid 12) := box6980_13_gram83_run8Rows.map Grid.ofRows
private theorem box6980_13_gram83_run8_eq : (box6980_13_gram83_run0.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b586867370637653)) = box6980_13_gram83_run8 := by decide +kernel

private def box6980_13_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run8.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b1527152))).map Grid.toRows)
private def box6980_13_gram83_run16 : Option (Grid 12) := box6980_13_gram83_run16Rows.map Grid.ofRows
private theorem box6980_13_gram83_run16_eq : (box6980_13_gram83_run8.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b1527152)) = box6980_13_gram83_run16 := by decide +kernel

private def box6980_13_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run16.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152))).map Grid.toRows)
private def box6980_13_gram83_run24 : Option (Grid 12) := box6980_13_gram83_run24Rows.map Grid.ofRows
private theorem box6980_13_gram83_run24_eq : (box6980_13_gram83_run16.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152)) = box6980_13_gram83_run24 := by decide +kernel

private def box6980_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run24.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152))).map Grid.toRows)
private def box6980_13_gram83_run32 : Option (Grid 12) := box6980_13_gram83_run32Rows.map Grid.ofRows
private theorem box6980_13_gram83_run32_eq : (box6980_13_gram83_run24.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152)) = box6980_13_gram83_run32 := by decide +kernel

private def box6980_13_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run32.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b5717251652121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072))).map Grid.toRows)
private def box6980_13_gram83_run40 : Option (Grid 12) := box6980_13_gram83_run40Rows.map Grid.ofRows
private theorem box6980_13_gram83_run40_eq : (box6980_13_gram83_run32.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b5717251652121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072)) = box6980_13_gram83_run40 := by decide +kernel

private def box6980_13_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run40.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b57172516521217053107063765350727152725121705310706376535072715272512170531070637653))).map Grid.toRows)
private def box6980_13_gram83_run48 : Option (Grid 12) := box6980_13_gram83_run48Rows.map Grid.ofRows
private theorem box6980_13_gram83_run48_eq : (box6980_13_gram83_run40.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b57172516521217053107063765350727152725121705310706376535072715272512170531070637653)) = box6980_13_gram83_run48 := by decide +kernel

private def box6980_13_gram83_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run48.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063))).map Grid.toRows)
private def box6980_13_gram83_run56 : Option (Grid 12) := box6980_13_gram83_run56Rows.map Grid.ofRows
private theorem box6980_13_gram83_run56_eq : (box6980_13_gram83_run48.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063)) = box6980_13_gram83_run56 := by decide +kernel

private def box6980_13_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run56.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b5717251652121705310))).map Grid.toRows)
private def box6980_13_gram83_run64 : Option (Grid 12) := box6980_13_gram83_run64Rows.map Grid.ofRows
private theorem box6980_13_gram83_run64_eq : (box6980_13_gram83_run56.bind (run row6980Orientation.signs 8 0xb165b1a4a17470638753765350727152b5717251652121705310)) = box6980_13_gram83_run64 := by decide +kernel

private def box6980_13_gram83_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_run64.bind (run row6980Orientation.signs 5 0xb165b1a4a17470638753))).map Grid.toRows)
private def box6980_13_gram83_run72 : Option (Grid 12) := box6980_13_gram83_run72Rows.map Grid.ofRows
private theorem box6980_13_gram83_run72_eq : (box6980_13_gram83_run64.bind (run row6980Orientation.signs 5 0xb165b1a4a17470638753)) = box6980_13_gram83_run72 := by decide +kernel

private theorem box6980_13_gram83_run : box6980_13_gram69_right.bind (run row6980Orientation.signs 77 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b58686737063765350727152725121705310507272515031) = box6980_13_gram83_run72 :=
  run_from_eq row6980Orientation.signs 8 69 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b58686737063765350727152725121705310507272515031 box6980_13_gram83_run0_eq (run_from_eq row6980Orientation.signs 8 61 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b586867370637653 box6980_13_gram83_run8_eq (run_from_eq row6980Orientation.signs 8 53 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b1527152 box6980_13_gram83_run16_eq (run_from_eq row6980Orientation.signs 8 45 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152 box6980_13_gram83_run24_eq (run_from_eq row6980Orientation.signs 8 37 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152 box6980_13_gram83_run32_eq (run_from_eq row6980Orientation.signs 8 29 0xb165b1a4a17470638753765350727152b5717251652121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072 box6980_13_gram83_run40_eq (run_from_eq row6980Orientation.signs 8 21 0xb165b1a4a17470638753765350727152b57172516521217053107063765350727152725121705310706376535072715272512170531070637653 box6980_13_gram83_run48_eq (run_from_eq row6980Orientation.signs 8 13 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063 box6980_13_gram83_run56_eq (run_from_eq row6980Orientation.signs 8 5 0xb165b1a4a17470638753765350727152b5717251652121705310 box6980_13_gram83_run64_eq (box6980_13_gram83_run72_eq)))))))))

private def box6980_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram83_run72 0 0 3 4 (49247074319746) false).map Grid.toRows)
private def box6980_13_gram83_left : Option (Grid 12) := box6980_13_gram83_leftRows.map Grid.ofRows
private theorem box6980_13_gram83_left_eq : splitChild? row6980Orientation.signs box6980_13_gram83_run72 0 0 3 4 (49247074319746) false = box6980_13_gram83_left := by decide +kernel

private def box6980_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram83_run72 0 0 3 4 (49247074319746) true).map Grid.toRows)
private def box6980_13_gram83_right : Option (Grid 12) := box6980_13_gram83_rightRows.map Grid.ofRows
private theorem box6980_13_gram83_right_eq : splitChild? row6980Orientation.signs box6980_13_gram83_run72 0 0 3 4 (49247074319746) true = box6980_13_gram83_right := by decide +kernel

private theorem box6980_13_gram84_run : box6980_13_gram83_left.bind (run row6980Orientation.signs 0 0x0) = box6980_13_gram83_left :=
  run_from_zero row6980Orientation.signs 0 box6980_13_gram83_left

private def box6980_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram83_left 0 0 1 5 (11449681281803) false).map Grid.toRows)
private def box6980_13_gram84_left : Option (Grid 12) := box6980_13_gram84_leftRows.map Grid.ofRows
private theorem box6980_13_gram84_left_eq : splitChild? row6980Orientation.signs box6980_13_gram83_left 0 0 1 5 (11449681281803) false = box6980_13_gram84_left := by decide +kernel

private def box6980_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row6980Orientation.signs box6980_13_gram83_left 0 0 1 5 (11449681281803) true).map Grid.toRows)
private def box6980_13_gram84_right : Option (Grid 12) := box6980_13_gram84_rightRows.map Grid.ofRows
private theorem box6980_13_gram84_right_eq : splitChild? row6980Orientation.signs box6980_13_gram83_left 0 0 1 5 (11449681281803) true = box6980_13_gram84_right := by decide +kernel

private def box6980_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram84_left.bind (run row6980Orientation.signs 8 0x3210327521755173715221707130705272515031))).map Grid.toRows)
private def box6980_13_gram85_run0 : Option (Grid 12) := box6980_13_gram85_run0Rows.map Grid.ofRows
private theorem box6980_13_gram85_run0_eq : (box6980_13_gram84_left.bind (run row6980Orientation.signs 8 0x3210327521755173715221707130705272515031)) = box6980_13_gram85_run0 := by decide +kernel

private def box6980_13_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram85_run0.bind (run row6980Orientation.signs 2 0x32103275))).map Grid.toRows)
private def box6980_13_gram85_run8 : Option (Grid 12) := box6980_13_gram85_run8Rows.map Grid.ofRows
private theorem box6980_13_gram85_run8_eq : (box6980_13_gram85_run0.bind (run row6980Orientation.signs 2 0x32103275)) = box6980_13_gram85_run8 := by decide +kernel

private theorem box6980_13_gram85_run : box6980_13_gram84_left.bind (run row6980Orientation.signs 10 0x3210327521755173715221707130705272515031) = box6980_13_gram85_run8 :=
  run_from_eq row6980Orientation.signs 8 2 0x3210327521755173715221707130705272515031 box6980_13_gram85_run0_eq (box6980_13_gram85_run8_eq)

def box6980_13_gram85 : Tree 12 := .close 10 0x3210327521755173715221707130705272515031
private theorem box6980_13_gram85_checked : box6980_13_gram85.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box6980_13_gram85_run (by decide +kernel)

private def box6980_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram84_right.bind (run row6980Orientation.signs 4 0x1073715270525031))).map Grid.toRows)
private def box6980_13_gram86_run0 : Option (Grid 12) := box6980_13_gram86_run0Rows.map Grid.ofRows
private theorem box6980_13_gram86_run0_eq : (box6980_13_gram84_right.bind (run row6980Orientation.signs 4 0x1073715270525031)) = box6980_13_gram86_run0 := by decide +kernel

private theorem box6980_13_gram86_run : box6980_13_gram84_right.bind (run row6980Orientation.signs 4 0x1073715270525031) = box6980_13_gram86_run0 :=
  box6980_13_gram86_run0_eq

def box6980_13_gram86 : Tree 12 := .close 4 0x1073715270525031
private theorem box6980_13_gram86_checked : box6980_13_gram86.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram86_run (by decide +kernel)

def box6980_13_gram84 : Tree 12 := .split 0 0x0 1 5 (11449681281803) box6980_13_gram85 box6980_13_gram86
private theorem box6980_13_gram84_checked : box6980_13_gram84.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram84_run box6980_13_gram84_left_eq box6980_13_gram84_right_eq box6980_13_gram85_checked box6980_13_gram86_checked

private def box6980_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram83_right.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b57172516051a04184314031827021705310))).map Grid.toRows)
private def box6980_13_gram87_run0 : Option (Grid 12) := box6980_13_gram87_run0Rows.map Grid.ofRows
private theorem box6980_13_gram87_run0_eq : (box6980_13_gram83_right.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b57172516051a04184314031827021705310)) = box6980_13_gram87_run0 := by decide +kernel

private def box6980_13_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b571))).map Grid.toRows)
private def box6980_13_gram87_run8 : Option (Grid 12) := box6980_13_gram87_run8Rows.map Grid.ofRows
private theorem box6980_13_gram87_run8_eq : (box6980_13_gram87_run0.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b571)) = box6980_13_gram87_run8 := by decide +kernel

private def box6980_13_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a1747483))).map Grid.toRows)
private def box6980_13_gram87_run16 : Option (Grid 12) := box6980_13_gram87_run16Rows.map Grid.ofRows
private theorem box6980_13_gram87_run16_eq : (box6980_13_gram87_run8.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a1747483)) = box6980_13_gram87_run16 := by decide +kernel

private def box6980_13_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521))).map Grid.toRows)
private def box6980_13_gram87_run24 : Option (Grid 12) := box6980_13_gram87_run24Rows.map Grid.ofRows
private theorem box6980_13_gram87_run24_eq : (box6980_13_gram87_run16.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521)) = box6980_13_gram87_run24 := by decide +kernel

private def box6980_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a174706376537453))).map Grid.toRows)
private def box6980_13_gram87_run32 : Option (Grid 12) := box6980_13_gram87_run32Rows.map Grid.ofRows
private theorem box6980_13_gram87_run32_eq : (box6980_13_gram87_run24.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a174706376537453)) = box6980_13_gram87_run32 := by decide +kernel

private def box6980_13_gram87_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run32.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310))).map Grid.toRows)
private def box6980_13_gram87_run40 : Option (Grid 12) := box6980_13_gram87_run40Rows.map Grid.ofRows
private theorem box6980_13_gram87_run40_eq : (box6980_13_gram87_run32.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310)) = box6980_13_gram87_run40 := by decide +kernel

private def box6980_13_gram87_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run40.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571))).map Grid.toRows)
private def box6980_13_gram87_run48 : Option (Grid 12) := box6980_13_gram87_run48Rows.map Grid.ofRows
private theorem box6980_13_gram87_run48_eq : (box6980_13_gram87_run40.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571)) = box6980_13_gram87_run48 := by decide +kernel

private def box6980_13_gram87_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run48.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a1748673))).map Grid.toRows)
private def box6980_13_gram87_run56 : Option (Grid 12) := box6980_13_gram87_run56Rows.map Grid.ofRows
private theorem box6980_13_gram87_run56_eq : (box6980_13_gram87_run48.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a1748673)) = box6980_13_gram87_run56 := by decide +kernel

private def box6980_13_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run56.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b470))).map Grid.toRows)
private def box6980_13_gram87_run64 : Option (Grid 12) := box6980_13_gram87_run64Rows.map Grid.ofRows
private theorem box6980_13_gram87_run64_eq : (box6980_13_gram87_run56.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b470)) = box6980_13_gram87_run64 := by decide +kernel

private def box6980_13_gram87_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run64.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052))).map Grid.toRows)
private def box6980_13_gram87_run72 : Option (Grid 12) := box6980_13_gram87_run72Rows.map Grid.ofRows
private theorem box6980_13_gram87_run72_eq : (box6980_13_gram87_run64.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052)) = box6980_13_gram87_run72 := by decide +kernel

private def box6980_13_gram87_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run72.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a174))).map Grid.toRows)
private def box6980_13_gram87_run80 : Option (Grid 12) := box6980_13_gram87_run80Rows.map Grid.ofRows
private theorem box6980_13_gram87_run80_eq : (box6980_13_gram87_run72.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a174)) = box6980_13_gram87_run80 := by decide +kernel

private def box6980_13_gram87_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run80.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a65164517251652182704270))).map Grid.toRows)
private def box6980_13_gram87_run88 : Option (Grid 12) := box6980_13_gram87_run88Rows.map Grid.ofRows
private theorem box6980_13_gram87_run88_eq : (box6980_13_gram87_run80.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a65164517251652182704270)) = box6980_13_gram87_run88 := by decide +kernel

private def box6980_13_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run88.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a17495648673875376537453615350727152))).map Grid.toRows)
private def box6980_13_gram87_run96 : Option (Grid 12) := box6980_13_gram87_run96Rows.map Grid.ofRows
private theorem box6980_13_gram87_run96_eq : (box6980_13_gram87_run88.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a17495648673875376537453615350727152)) = box6980_13_gram87_run96 := by decide +kernel

private def box6980_13_gram87_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run96.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a174))).map Grid.toRows)
private def box6980_13_gram87_run104 : Option (Grid 12) := box6980_13_gram87_run104Rows.map Grid.ofRows
private theorem box6980_13_gram87_run104_eq : (box6980_13_gram87_run96.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a174)) = box6980_13_gram87_run104 := by decide +kernel

private def box6980_13_gram87_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run104.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6))).map Grid.toRows)
private def box6980_13_gram87_run112 : Option (Grid 12) := box6980_13_gram87_run112Rows.map Grid.ofRows
private theorem box6980_13_gram87_run112_eq : (box6980_13_gram87_run104.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6)) = box6980_13_gram87_run112 := by decide +kernel

private def box6980_13_gram87_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run112.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a2517251))).map Grid.toRows)
private def box6980_13_gram87_run120 : Option (Grid 12) := box6980_13_gram87_run120Rows.map Grid.ofRows
private theorem box6980_13_gram87_run120_eq : (box6980_13_gram87_run112.bind (run row6980Orientation.signs 8 0x21b6b2a4b194917474539172b4627152974254616451a2517251)) = box6980_13_gram87_run120 := by decide +kernel

private def box6980_13_gram87_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram87_run120.bind (run row6980Orientation.signs 5 0x21b6b2a4b19491747453))).map Grid.toRows)
private def box6980_13_gram87_run128 : Option (Grid 12) := box6980_13_gram87_run128Rows.map Grid.ofRows
private theorem box6980_13_gram87_run128_eq : (box6980_13_gram87_run120.bind (run row6980Orientation.signs 5 0x21b6b2a4b19491747453)) = box6980_13_gram87_run128 := by decide +kernel

private theorem box6980_13_gram87_run : box6980_13_gram83_right.bind (run row6980Orientation.signs 133 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b57172516051a04184314031827021705310) = box6980_13_gram87_run128 :=
  run_from_eq row6980Orientation.signs 8 125 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b57172516051a04184314031827021705310 box6980_13_gram87_run0_eq (run_from_eq row6980Orientation.signs 8 117 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b571 box6980_13_gram87_run8_eq (run_from_eq row6980Orientation.signs 8 109 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a1747483 box6980_13_gram87_run16_eq (run_from_eq row6980Orientation.signs 8 101 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521 box6980_13_gram87_run24_eq (run_from_eq row6980Orientation.signs 8 93 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a174706376537453 box6980_13_gram87_run32_eq (run_from_eq row6980Orientation.signs 8 85 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310 box6980_13_gram87_run40_eq (run_from_eq row6980Orientation.signs 8 77 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571 box6980_13_gram87_run48_eq (run_from_eq row6980Orientation.signs 8 69 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a1748673 box6980_13_gram87_run56_eq (run_from_eq row6980Orientation.signs 8 61 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b470 box6980_13_gram87_run64_eq (run_from_eq row6980Orientation.signs 8 53 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052 box6980_13_gram87_run72_eq (run_from_eq row6980Orientation.signs 8 45 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a174 box6980_13_gram87_run80_eq (run_from_eq row6980Orientation.signs 8 37 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a65164517251652182704270 box6980_13_gram87_run88_eq (run_from_eq row6980Orientation.signs 8 29 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a17495648673875376537453615350727152 box6980_13_gram87_run96_eq (run_from_eq row6980Orientation.signs 8 21 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a174 box6980_13_gram87_run104_eq (run_from_eq row6980Orientation.signs 8 13 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6 box6980_13_gram87_run112_eq (run_from_eq row6980Orientation.signs 8 5 0x21b6b2a4b194917474539172b4627152974254616451a2517251 box6980_13_gram87_run120_eq (box6980_13_gram87_run128_eq))))))))))))))))

def box6980_13_gram87 : Tree 12 := .close 133 0x21b6b2a4b194917474539172b4627152974254616451a25172516521217042305310321064ba4298a2b6b28697859285827532758465a574a1749564867387537653745361535072715270525461a6516451725165218270427021705460531064ba84b99685b465a17487537453615350435072715270526052b571a571a6516451725160516521b4702170531064bab586b165b1a4a17486737653745361535043507271527052b571a571a65172516521b470a27021705310b586b165b1a4a574a17470637653745350435072b0627152b571725154316521217054105310b286b165b1a4a17474838673547370637653615350727152b57172516051a04184314031827021705310
private theorem box6980_13_gram87_checked : box6980_13_gram87.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram87_run (by decide +kernel)

def box6980_13_gram83 : Tree 12 := .split 77 0xb165b1a4a17470638753765350727152b571725165212170531070637653507271527251217053107063765350727152725121705310706376535072715272512170531070637653507271527251217053107063765350727152725121705310706376535072b1627152725121705310b28661535072b15271527251827021705310b58686737063765350727152725121705310507272515031 3 4 (49247074319746) box6980_13_gram84 box6980_13_gram87
private theorem box6980_13_gram83_checked : box6980_13_gram83.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram83_run box6980_13_gram83_left_eq box6980_13_gram83_right_eq box6980_13_gram84_checked box6980_13_gram87_checked

def box6980_13_gram69 : Tree 12 := .split 4 0x7063765321704210 1 5 (-3537336555419) box6980_13_gram70 box6980_13_gram83
private theorem box6980_13_gram69_checked : box6980_13_gram69.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box6980_13_gram69_run box6980_13_gram69_left_eq box6980_13_gram69_right_eq box6980_13_gram70_checked box6980_13_gram83_checked

private def box6980_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram68_right.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b2867285826593845483547370638753765384314031652182702170))).map Grid.toRows)
private def box6980_13_gram88_run0 : Option (Grid 12) := box6980_13_gram88_run0Rows.map Grid.ofRows
private theorem box6980_13_gram88_run0_eq : (box6980_13_gram68_right.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b2867285826593845483547370638753765384314031652182702170)) = box6980_13_gram88_run0 := by decide +kernel

private def box6980_13_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram88_run0.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b28672858265938454835473))).map Grid.toRows)
private def box6980_13_gram88_run8 : Option (Grid 12) := box6980_13_gram88_run8Rows.map Grid.ofRows
private theorem box6980_13_gram88_run8_eq : (box6980_13_gram88_run0.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b28672858265938454835473)) = box6980_13_gram88_run8 := by decide +kernel

private def box6980_13_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram88_run8.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b0624351543165218270))).map Grid.toRows)
private def box6980_13_gram88_run16 : Option (Grid 12) := box6980_13_gram88_run16Rows.map Grid.ofRows
private theorem box6980_13_gram88_run16_eq : (box6980_13_gram88_run8.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b0624351543165218270)) = box6980_13_gram88_run16 := by decide +kernel

private def box6980_13_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram88_run16.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143))).map Grid.toRows)
private def box6980_13_gram88_run24 : Option (Grid 12) := box6980_13_gram88_run24Rows.map Grid.ofRows
private theorem box6980_13_gram88_run24_eq : (box6980_13_gram88_run16.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143)) = box6980_13_gram88_run24 := by decide +kernel

private def box6980_13_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram88_run24.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b47021704250429897859385928572854275))).map Grid.toRows)
private def box6980_13_gram88_run32 : Option (Grid 12) := box6980_13_gram88_run32Rows.map Grid.ofRows
private theorem box6980_13_gram88_run32_eq : (box6980_13_gram88_run24.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b47021704250429897859385928572854275)) = box6980_13_gram88_run32 := by decide +kernel

private def box6980_13_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram88_run32.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b470))).map Grid.toRows)
private def box6980_13_gram88_run40 : Option (Grid 12) := box6980_13_gram88_run40Rows.map Grid.ofRows
private theorem box6980_13_gram88_run40_eq : (box6980_13_gram88_run32.bind (run row6980Orientation.signs 8 0x64b9b47696859673867364737653954397426451435172516521b470)) = box6980_13_gram88_run40 := by decide +kernel

private def box6980_13_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_13_gram88_run40.bind (run row6980Orientation.signs 6 0x64b9b4769685967386736473))).map Grid.toRows)
private def box6980_13_gram88_run48 : Option (Grid 12) := box6980_13_gram88_run48Rows.map Grid.ofRows
private theorem box6980_13_gram88_run48_eq : (box6980_13_gram88_run40.bind (run row6980Orientation.signs 6 0x64b9b4769685967386736473)) = box6980_13_gram88_run48 := by decide +kernel

private theorem box6980_13_gram88_run : box6980_13_gram68_right.bind (run row6980Orientation.signs 54 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b2867285826593845483547370638753765384314031652182702170) = box6980_13_gram88_run48 :=
  run_from_eq row6980Orientation.signs 8 46 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b2867285826593845483547370638753765384314031652182702170 box6980_13_gram88_run0_eq (run_from_eq row6980Orientation.signs 8 38 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b28672858265938454835473 box6980_13_gram88_run8_eq (run_from_eq row6980Orientation.signs 8 30 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b0624351543165218270 box6980_13_gram88_run16_eq (run_from_eq row6980Orientation.signs 8 22 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143 box6980_13_gram88_run24_eq (run_from_eq row6980Orientation.signs 8 14 0x64b9b47696859673867364737653954397426451435172516521b47021704250429897859385928572854275 box6980_13_gram88_run32_eq (run_from_eq row6980Orientation.signs 8 6 0x64b9b47696859673867364737653954397426451435172516521b470 box6980_13_gram88_run40_eq (box6980_13_gram88_run48_eq))))))

def box6980_13_gram88 : Tree 12 := .close 54 0x64b9b47696859673867364737653954397426451435172516521b4702170425042989785938592857285427582655374847354737453615395435143704350435072b062435154316521827021705387b2867285826593845483547370638753765384314031652182702170
private theorem box6980_13_gram88_checked : box6980_13_gram88.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box6980_13_gram88_run (by decide +kernel)

def box6980_13_gram68 : Tree 12 := .split 21 0x538772858163827072858673706387537653827053877285826570638753765365218270538770638753 3 4 (70811856537165) box6980_13_gram69 box6980_13_gram88
theorem box6980_13_gram68_checked : box6980_13_gram68.checkToFrom row6980Orientation.signs (fun _ => false) box6980_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box6980_13_gram68_run box6980_13_gram68_left_eq box6980_13_gram68_right_eq box6980_13_gram69_checked box6980_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
