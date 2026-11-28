module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box08.Bounds

/-! # Gram checks for row 21110 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_8_gram5_run : box21110_8_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_8_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_8_gram4_left

private def box21110_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram4_left 0 0 1 2 (82735117233001) false).map Grid.toRows)
private def box21110_8_gram5_left : Option (Grid 12) := box21110_8_gram5_leftRows.map Grid.ofRows
private theorem box21110_8_gram5_left_eq : splitChild? row21110Orientation.signs box21110_8_gram4_left 0 0 1 2 (82735117233001) false = box21110_8_gram5_left := by decide +kernel

private def box21110_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram4_left 0 0 1 2 (82735117233001) true).map Grid.toRows)
private def box21110_8_gram5_right : Option (Grid 12) := box21110_8_gram5_rightRows.map Grid.ofRows
private theorem box21110_8_gram5_right_eq : splitChild? row21110Orientation.signs box21110_8_gram4_left 0 0 1 2 (82735117233001) true = box21110_8_gram5_right := by decide +kernel

private def box21110_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram5_left.bind (run row21110Orientation.signs 9 0x532150215410321021535321502132102153))).map Grid.toRows)
private def box21110_8_gram6_run0 : Option (Grid 12) := box21110_8_gram6_run0Rows.map Grid.ofRows
private theorem box21110_8_gram6_run0_eq : (box21110_8_gram5_left.bind (run row21110Orientation.signs 9 0x532150215410321021535321502132102153)) = box21110_8_gram6_run0 := by decide +kernel

private theorem box21110_8_gram6_run : box21110_8_gram5_left.bind (run row21110Orientation.signs 9 0x532150215410321021535321502132102153) = box21110_8_gram6_run0 :=
  box21110_8_gram6_run0_eq

private def box21110_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram6_run0 0 0 0 7 (147355578747246) false).map Grid.toRows)
private def box21110_8_gram6_left : Option (Grid 12) := box21110_8_gram6_leftRows.map Grid.ofRows
private theorem box21110_8_gram6_left_eq : splitChild? row21110Orientation.signs box21110_8_gram6_run0 0 0 0 7 (147355578747246) false = box21110_8_gram6_left := by decide +kernel

private def box21110_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram6_run0 0 0 0 7 (147355578747246) true).map Grid.toRows)
private def box21110_8_gram6_right : Option (Grid 12) := box21110_8_gram6_rightRows.map Grid.ofRows
private theorem box21110_8_gram6_right_eq : splitChild? row21110Orientation.signs box21110_8_gram6_run0 0 0 0 7 (147355578747246) true = box21110_8_gram6_right := by decide +kernel

private def box21110_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram6_left.bind (run row21110Orientation.signs 30 0x907696409076964090769640907696409076964090767621964061406052654363407194907260529132927392536543957374537351745075207120))).map Grid.toRows)
private def box21110_8_gram7_run0 : Option (Grid 12) := box21110_8_gram7_run0Rows.map Grid.ofRows
private theorem box21110_8_gram7_run0_eq : (box21110_8_gram6_left.bind (run row21110Orientation.signs 30 0x907696409076964090769640907696409076964090767621964061406052654363407194907260529132927392536543957374537351745075207120)) = box21110_8_gram7_run0 := by decide +kernel

private theorem box21110_8_gram7_run : box21110_8_gram6_left.bind (run row21110Orientation.signs 30 0x907696409076964090769640907696409076964090767621964061406052654363407194907260529132927392536543957374537351745075207120) = box21110_8_gram7_run0 :=
  box21110_8_gram7_run0_eq

private def box21110_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram7_run0 0 0 1 2 (67419924236921) false).map Grid.toRows)
private def box21110_8_gram7_left : Option (Grid 12) := box21110_8_gram7_leftRows.map Grid.ofRows
private theorem box21110_8_gram7_left_eq : splitChild? row21110Orientation.signs box21110_8_gram7_run0 0 0 1 2 (67419924236921) false = box21110_8_gram7_left := by decide +kernel

private def box21110_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram7_run0 0 0 1 2 (67419924236921) true).map Grid.toRows)
private def box21110_8_gram7_right : Option (Grid 12) := box21110_8_gram7_rightRows.map Grid.ofRows
private theorem box21110_8_gram7_right_eq : splitChild? row21110Orientation.signs box21110_8_gram7_run0 0 0 1 2 (67419924236921) true = box21110_8_gram7_right := by decide +kernel

private def box21110_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram7_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_8_gram8_run0 : Option (Grid 12) := box21110_8_gram8_run0Rows.map Grid.ofRows
private theorem box21110_8_gram8_run0_eq : (box21110_8_gram7_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_8_gram8_run0 := by decide +kernel

private theorem box21110_8_gram8_run : box21110_8_gram7_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_8_gram8_run0 :=
  box21110_8_gram8_run0_eq

def box21110_8_gram8 : Tree 12 := .close 2 0x31203251
private theorem box21110_8_gram8_checked : box21110_8_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram8_run (by decide +kernel)

private def box21110_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram7_right.bind (run row21110Orientation.signs 28 0x7094907390437390937093409076709490747364607276427690749096407485907385327532827154318231423173215321712042103210))).map Grid.toRows)
private def box21110_8_gram9_run0 : Option (Grid 12) := box21110_8_gram9_run0Rows.map Grid.ofRows
private theorem box21110_8_gram9_run0_eq : (box21110_8_gram7_right.bind (run row21110Orientation.signs 28 0x7094907390437390937093409076709490747364607276427690749096407485907385327532827154318231423173215321712042103210)) = box21110_8_gram9_run0 := by decide +kernel

private theorem box21110_8_gram9_run : box21110_8_gram7_right.bind (run row21110Orientation.signs 28 0x7094907390437390937093409076709490747364607276427690749096407485907385327532827154318231423173215321712042103210) = box21110_8_gram9_run0 :=
  box21110_8_gram9_run0_eq

def box21110_8_gram9 : Tree 12 := .close 28 0x7094907390437390937093409076709490747364607276427690749096407485907385327532827154318231423173215321712042103210
private theorem box21110_8_gram9_checked : box21110_8_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram9_run (by decide +kernel)

def box21110_8_gram7 : Tree 12 := .split 30 0x907696409076964090769640907696409076964090767621964061406052654363407194907260529132927392536543957374537351745075207120 1 2 (67419924236921) box21110_8_gram8 box21110_8_gram9
private theorem box21110_8_gram7_checked : box21110_8_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram7_run box21110_8_gram7_left_eq box21110_8_gram7_right_eq box21110_8_gram8_checked box21110_8_gram9_checked

private theorem box21110_8_gram10_run : box21110_8_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_8_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_8_gram6_right

private def box21110_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram6_right 0 0 1 2 (67419924236921) false).map Grid.toRows)
private def box21110_8_gram10_left : Option (Grid 12) := box21110_8_gram10_leftRows.map Grid.ofRows
private theorem box21110_8_gram10_left_eq : splitChild? row21110Orientation.signs box21110_8_gram6_right 0 0 1 2 (67419924236921) false = box21110_8_gram10_left := by decide +kernel

private def box21110_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram6_right 0 0 1 2 (67419924236921) true).map Grid.toRows)
private def box21110_8_gram10_right : Option (Grid 12) := box21110_8_gram10_rightRows.map Grid.ofRows
private theorem box21110_8_gram10_right_eq : splitChild? row21110Orientation.signs box21110_8_gram6_right 0 0 1 2 (67419924236921) true = box21110_8_gram10_right := by decide +kernel

private def box21110_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram10_left.bind (run row21110Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21110_8_gram11_run0 : Option (Grid 12) := box21110_8_gram11_run0Rows.map Grid.ofRows
private theorem box21110_8_gram11_run0_eq : (box21110_8_gram10_left.bind (run row21110Orientation.signs 2 0x31203251)) = box21110_8_gram11_run0 := by decide +kernel

private theorem box21110_8_gram11_run : box21110_8_gram10_left.bind (run row21110Orientation.signs 2 0x31203251) = box21110_8_gram11_run0 :=
  box21110_8_gram11_run0_eq

def box21110_8_gram11 : Tree 12 := .close 2 0x31203251
private theorem box21110_8_gram11_checked : box21110_8_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram11_run (by decide +kernel)

private def box21110_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram10_right.bind (run row21110Orientation.signs 29 0x90766052964090766543a0517621964063406140a15460529042a451904154109154957392739253654375325431732153215021712042103210))).map Grid.toRows)
private def box21110_8_gram12_run0 : Option (Grid 12) := box21110_8_gram12_run0Rows.map Grid.ofRows
private theorem box21110_8_gram12_run0_eq : (box21110_8_gram10_right.bind (run row21110Orientation.signs 29 0x90766052964090766543a0517621964063406140a15460529042a451904154109154957392739253654375325431732153215021712042103210)) = box21110_8_gram12_run0 := by decide +kernel

private theorem box21110_8_gram12_run : box21110_8_gram10_right.bind (run row21110Orientation.signs 29 0x90766052964090766543a0517621964063406140a15460529042a451904154109154957392739253654375325431732153215021712042103210) = box21110_8_gram12_run0 :=
  box21110_8_gram12_run0_eq

private def box21110_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram12_run0 0 0 0 7 (157315116672856) false).map Grid.toRows)
private def box21110_8_gram12_left : Option (Grid 12) := box21110_8_gram12_leftRows.map Grid.ofRows
private theorem box21110_8_gram12_left_eq : splitChild? row21110Orientation.signs box21110_8_gram12_run0 0 0 0 7 (157315116672856) false = box21110_8_gram12_left := by decide +kernel

private def box21110_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram12_run0 0 0 0 7 (157315116672856) true).map Grid.toRows)
private def box21110_8_gram12_right : Option (Grid 12) := box21110_8_gram12_rightRows.map Grid.ofRows
private theorem box21110_8_gram12_right_eq : splitChild? row21110Orientation.signs box21110_8_gram12_run0 0 0 0 7 (157315116672856) true = box21110_8_gram12_right := by decide +kernel

private def box21110_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram12_left.bind (run row21110Orientation.signs 32 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532867176217690a490749073909640864093407340634061409076a495804360729532769074909640954090769273845374538532827176217321964061407120))).map Grid.toRows)
private def box21110_8_gram13_run0 : Option (Grid 12) := box21110_8_gram13_run0Rows.map Grid.ofRows
private theorem box21110_8_gram13_run0_eq : (box21110_8_gram12_left.bind (run row21110Orientation.signs 32 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532867176217690a490749073909640864093407340634061409076a495804360729532769074909640954090769273845374538532827176217321964061407120)) = box21110_8_gram13_run0 := by decide +kernel

private def box21110_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram13_run0.bind (run row21110Orientation.signs 32 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532))).map Grid.toRows)
private def box21110_8_gram13_run32 : Option (Grid 12) := box21110_8_gram13_run32Rows.map Grid.ofRows
private theorem box21110_8_gram13_run32_eq : (box21110_8_gram13_run0.bind (run row21110Orientation.signs 32 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532)) = box21110_8_gram13_run32 := by decide +kernel

private def box21110_8_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram13_run32.bind (run row21110Orientation.signs 10 0x906490726072926196a0769096406140a6b88697))).map Grid.toRows)
private def box21110_8_gram13_run64 : Option (Grid 12) := box21110_8_gram13_run64Rows.map Grid.ofRows
private theorem box21110_8_gram13_run64_eq : (box21110_8_gram13_run32.bind (run row21110Orientation.signs 10 0x906490726072926196a0769096406140a6b88697)) = box21110_8_gram13_run64 := by decide +kernel

private theorem box21110_8_gram13_run : box21110_8_gram12_left.bind (run row21110Orientation.signs 74 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532867176217690a490749073909640864093407340634061409076a495804360729532769074909640954090769273845374538532827176217321964061407120) = box21110_8_gram13_run64 :=
  run_from_eq row21110Orientation.signs 32 42 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532867176217690a490749073909640864093407340634061409076a495804360729532769074909640954090769273845374538532827176217321964061407120 box21110_8_gram13_run0_eq (run_from_eq row21110Orientation.signs 32 10 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532 box21110_8_gram13_run32_eq (box21110_8_gram13_run64_eq))

def box21110_8_gram13 : Tree 12 := .close 74 0x906490726072926196a0769096406140a6b88697a8b6a0b69076b084a854a054b0838573927380736072867198417621a6907690a4907390964086408540934091406140b486b38690768475a054807360727532867176217690a490749073909640864093407340634061409076a495804360729532769074909640954090769273845374538532827176217321964061407120
private theorem box21110_8_gram13_checked : box21110_8_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram13_run (by decide +kernel)

private def box21110_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram12_right.bind (run row21110Orientation.signs 1 0x9640))).map Grid.toRows)
private def box21110_8_gram14_run0 : Option (Grid 12) := box21110_8_gram14_run0Rows.map Grid.ofRows
private theorem box21110_8_gram14_run0_eq : (box21110_8_gram12_right.bind (run row21110Orientation.signs 1 0x9640)) = box21110_8_gram14_run0 := by decide +kernel

private theorem box21110_8_gram14_run : box21110_8_gram12_right.bind (run row21110Orientation.signs 1 0x9640) = box21110_8_gram14_run0 :=
  box21110_8_gram14_run0_eq

private def box21110_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram14_run0 0 0 1 2 (75077520734961) false).map Grid.toRows)
private def box21110_8_gram14_left : Option (Grid 12) := box21110_8_gram14_leftRows.map Grid.ofRows
private theorem box21110_8_gram14_left_eq : splitChild? row21110Orientation.signs box21110_8_gram14_run0 0 0 1 2 (75077520734961) false = box21110_8_gram14_left := by decide +kernel

private def box21110_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram14_run0 0 0 1 2 (75077520734961) true).map Grid.toRows)
private def box21110_8_gram14_right : Option (Grid 12) := box21110_8_gram14_rightRows.map Grid.ofRows
private theorem box21110_8_gram14_right_eq : splitChild? row21110Orientation.signs box21110_8_gram14_run0 0 0 1 2 (75077520734961) true = box21110_8_gram14_right := by decide +kernel

private def box21110_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram14_left.bind (run row21110Orientation.signs 32 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a0548453605298328532867182719841a690a490964091409076a054927365437621a4909640634061409076a0546052654281328271a45154314231762173215321502171203210))).map Grid.toRows)
private def box21110_8_gram15_run0 : Option (Grid 12) := box21110_8_gram15_run0Rows.map Grid.ofRows
private theorem box21110_8_gram15_run0_eq : (box21110_8_gram14_left.bind (run row21110Orientation.signs 32 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a0548453605298328532867182719841a690a490964091409076a054927365437621a4909640634061409076a0546052654281328271a45154314231762173215321502171203210)) = box21110_8_gram15_run0 := by decide +kernel

private def box21110_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram15_run0.bind (run row21110Orientation.signs 18 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a054845360529832))).map Grid.toRows)
private def box21110_8_gram15_run32 : Option (Grid 12) := box21110_8_gram15_run32Rows.map Grid.ofRows
private theorem box21110_8_gram15_run32_eq : (box21110_8_gram15_run0.bind (run row21110Orientation.signs 18 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a054845360529832)) = box21110_8_gram15_run32 := by decide +kernel

private theorem box21110_8_gram15_run : box21110_8_gram14_left.bind (run row21110Orientation.signs 50 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a0548453605298328532867182719841a690a490964091409076a054927365437621a4909640634061409076a0546052654281328271a45154314231762173215321502171203210) = box21110_8_gram15_run32 :=
  run_from_eq row21110Orientation.signs 32 18 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a0548453605298328532867182719841a690a490964091409076a054927365437621a4909640634061409076a0546052654281328271a45154314231762173215321502171203210 box21110_8_gram15_run0_eq (box21110_8_gram15_run32_eq)

def box21110_8_gram15 : Tree 12 := .close 50 0xa8b6a85486717621a690a4909640614086baa6b88697a8b69076a854a0548453605298328532867182719841a690a490964091409076a054927365437621a4909640634061409076a0546052654281328271a45154314231762173215321502171203210
private theorem box21110_8_gram15_checked : box21110_8_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram15_run (by decide +kernel)

private def box21110_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram14_right.bind (run row21110Orientation.signs 32 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254a05484538532813280328271a690a490a35096409076a0547621a490964061405410907660526542a451a251a051543142317621652153215021712042103210))).map Grid.toRows)
private def box21110_8_gram16_run0 : Option (Grid 12) := box21110_8_gram16_run0Rows.map Grid.ofRows
private theorem box21110_8_gram16_run0_eq : (box21110_8_gram14_right.bind (run row21110Orientation.signs 32 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254a05484538532813280328271a690a490a35096409076a0547621a490964061405410907660526542a451a251a051543142317621652153215021712042103210)) = box21110_8_gram16_run0 := by decide +kernel

private def box21110_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram16_run0.bind (run row21110Orientation.signs 32 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254))).map Grid.toRows)
private def box21110_8_gram16_run32 : Option (Grid 12) := box21110_8_gram16_run32Rows.map Grid.ofRows
private theorem box21110_8_gram16_run32_eq : (box21110_8_gram16_run0.bind (run row21110Orientation.signs 32 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254)) = box21110_8_gram16_run32 := by decide +kernel

private def box21110_8_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram16_run32.bind (run row21110Orientation.signs 2 0xa8b6a854))).map Grid.toRows)
private def box21110_8_gram16_run64 : Option (Grid 12) := box21110_8_gram16_run64Rows.map Grid.ofRows
private theorem box21110_8_gram16_run64_eq : (box21110_8_gram16_run32.bind (run row21110Orientation.signs 2 0xa8b6a854)) = box21110_8_gram16_run64 := by decide +kernel

private theorem box21110_8_gram16_run : box21110_8_gram14_right.bind (run row21110Orientation.signs 66 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254a05484538532813280328271a690a490a35096409076a0547621a490964061405410907660526542a451a251a051543142317621652153215021712042103210) = box21110_8_gram16_run64 :=
  run_from_eq row21110Orientation.signs 32 34 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254a05484538532813280328271a690a490a35096409076a0547621a490964061405410907660526542a451a251a051543142317621652153215021712042103210 box21110_8_gram16_run0_eq (run_from_eq row21110Orientation.signs 32 2 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254 box21110_8_gram16_run32_eq (box21110_8_gram16_run64_eq))

def box21110_8_gram16 : Tree 12 := .close 66 0xa8b6a85485a38453a6b0a690a490a8409640864086baa6b8a3b8a8b6907685a4a854a354a054b0838453b3a285328271a690a4909640864086bab2a69076a854a354a254a05484538532813280328271a690a490a35096409076a0547621a490964061405410907660526542a451a251a051543142317621652153215021712042103210
private theorem box21110_8_gram16_checked : box21110_8_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram16_run (by decide +kernel)

def box21110_8_gram14 : Tree 12 := .split 1 0x9640 1 2 (75077520734961) box21110_8_gram15 box21110_8_gram16
private theorem box21110_8_gram14_checked : box21110_8_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram14_run box21110_8_gram14_left_eq box21110_8_gram14_right_eq box21110_8_gram15_checked box21110_8_gram16_checked

def box21110_8_gram12 : Tree 12 := .split 29 0x90766052964090766543a0517621964063406140a15460529042a451904154109154957392739253654375325431732153215021712042103210 0 7 (157315116672856) box21110_8_gram13 box21110_8_gram14
private theorem box21110_8_gram12_checked : box21110_8_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram12_run box21110_8_gram12_left_eq box21110_8_gram12_right_eq box21110_8_gram13_checked box21110_8_gram14_checked

def box21110_8_gram10 : Tree 12 := .split 0 0x0 1 2 (67419924236921) box21110_8_gram11 box21110_8_gram12
private theorem box21110_8_gram10_checked : box21110_8_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram10_run box21110_8_gram10_left_eq box21110_8_gram10_right_eq box21110_8_gram11_checked box21110_8_gram12_checked

def box21110_8_gram6 : Tree 12 := .split 9 0x532150215410321021535321502132102153 0 7 (147355578747246) box21110_8_gram7 box21110_8_gram10
private theorem box21110_8_gram6_checked : box21110_8_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram6_run box21110_8_gram6_left_eq box21110_8_gram6_right_eq box21110_8_gram7_checked box21110_8_gram10_checked

private def box21110_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram5_right.bind (run row21110Orientation.signs 17 0x90419273913273212130712054103210927392537321502121307120321021303210))).map Grid.toRows)
private def box21110_8_gram17_run0 : Option (Grid 12) := box21110_8_gram17_run0Rows.map Grid.ofRows
private theorem box21110_8_gram17_run0_eq : (box21110_8_gram5_right.bind (run row21110Orientation.signs 17 0x90419273913273212130712054103210927392537321502121307120321021303210)) = box21110_8_gram17_run0 := by decide +kernel

private theorem box21110_8_gram17_run : box21110_8_gram5_right.bind (run row21110Orientation.signs 17 0x90419273913273212130712054103210927392537321502121307120321021303210) = box21110_8_gram17_run0 :=
  box21110_8_gram17_run0_eq

private def box21110_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram17_run0 0 0 0 7 (147355578747246) false).map Grid.toRows)
private def box21110_8_gram17_left : Option (Grid 12) := box21110_8_gram17_leftRows.map Grid.ofRows
private theorem box21110_8_gram17_left_eq : splitChild? row21110Orientation.signs box21110_8_gram17_run0 0 0 0 7 (147355578747246) false = box21110_8_gram17_left := by decide +kernel

private def box21110_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram17_run0 0 0 0 7 (147355578747246) true).map Grid.toRows)
private def box21110_8_gram17_right : Option (Grid 12) := box21110_8_gram17_rightRows.map Grid.ofRows
private theorem box21110_8_gram17_right_eq : splitChild? row21110Orientation.signs box21110_8_gram17_run0 0 0 0 7 (147355578747246) true = box21110_8_gram17_right := by decide +kernel

private def box21110_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram17_left.bind (run row21110Orientation.signs 12 0x907390437390937093409073739093409073907273217120))).map Grid.toRows)
private def box21110_8_gram18_run0 : Option (Grid 12) := box21110_8_gram18_run0Rows.map Grid.ofRows
private theorem box21110_8_gram18_run0_eq : (box21110_8_gram17_left.bind (run row21110Orientation.signs 12 0x907390437390937093409073739093409073907273217120)) = box21110_8_gram18_run0 := by decide +kernel

private theorem box21110_8_gram18_run : box21110_8_gram17_left.bind (run row21110Orientation.signs 12 0x907390437390937093409073739093409073907273217120) = box21110_8_gram18_run0 :=
  box21110_8_gram18_run0_eq

def box21110_8_gram18 : Tree 12 := .close 12 0x907390437390937093409073739093409073907273217120
private theorem box21110_8_gram18_checked : box21110_8_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram18_run (by decide +kernel)

private def box21110_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram17_right.bind (run row21110Orientation.signs 2 0x61406543))).map Grid.toRows)
private def box21110_8_gram19_run0 : Option (Grid 12) := box21110_8_gram19_run0Rows.map Grid.ofRows
private theorem box21110_8_gram19_run0_eq : (box21110_8_gram17_right.bind (run row21110Orientation.signs 2 0x61406543)) = box21110_8_gram19_run0 := by decide +kernel

private theorem box21110_8_gram19_run : box21110_8_gram17_right.bind (run row21110Orientation.signs 2 0x61406543) = box21110_8_gram19_run0 :=
  box21110_8_gram19_run0_eq

private def box21110_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram19_run0 0 0 1 2 (92887774232686) false).map Grid.toRows)
private def box21110_8_gram19_left : Option (Grid 12) := box21110_8_gram19_leftRows.map Grid.ofRows
private theorem box21110_8_gram19_left_eq : splitChild? row21110Orientation.signs box21110_8_gram19_run0 0 0 1 2 (92887774232686) false = box21110_8_gram19_left := by decide +kernel

private def box21110_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_8_gram19_run0 0 0 1 2 (92887774232686) true).map Grid.toRows)
private def box21110_8_gram19_right : Option (Grid 12) := box21110_8_gram19_rightRows.map Grid.ofRows
private theorem box21110_8_gram19_right_eq : splitChild? row21110Orientation.signs box21110_8_gram19_run0 0 0 1 2 (92887774232686) true = box21110_8_gram19_right := by decide +kernel

private def box21110_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram19_left.bind (run row21110Orientation.signs 32 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a495738565439342904295328532813280328271a05195408540634061405410a15492738453605265429042853275328132803282715431823142316521732153215021712042103210))).map Grid.toRows)
private def box21110_8_gram20_run0 : Option (Grid 12) := box21110_8_gram20_run0Rows.map Grid.ofRows
private theorem box21110_8_gram20_run0_eq : (box21110_8_gram19_left.bind (run row21110Orientation.signs 32 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a495738565439342904295328532813280328271a05195408540634061405410a15492738453605265429042853275328132803282715431823142316521732153215021712042103210)) = box21110_8_gram20_run0 := by decide +kernel

private def box21110_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram20_run0.bind (run row21110Orientation.signs 32 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a4957385654393429042))).map Grid.toRows)
private def box21110_8_gram20_run32 : Option (Grid 12) := box21110_8_gram20_run32Rows.map Grid.ofRows
private theorem box21110_8_gram20_run32_eq : (box21110_8_gram20_run0.bind (run row21110Orientation.signs 32 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a4957385654393429042)) = box21110_8_gram20_run32 := by decide +kernel

private def box21110_8_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram20_run32.bind (run row21110Orientation.signs 12 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086ba))).map Grid.toRows)
private def box21110_8_gram20_run64 : Option (Grid 12) := box21110_8_gram20_run64Rows.map Grid.ofRows
private theorem box21110_8_gram20_run64_eq : (box21110_8_gram20_run32.bind (run row21110Orientation.signs 12 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086ba)) = box21110_8_gram20_run64 := by decide +kernel

private theorem box21110_8_gram20_run : box21110_8_gram19_left.bind (run row21110Orientation.signs 76 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a495738565439342904295328532813280328271a05195408540634061405410a15492738453605265429042853275328132803282715431823142316521732153215021712042103210) = box21110_8_gram20_run64 :=
  run_from_eq row21110Orientation.signs 32 44 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a495738565439342904295328532813280328271a05195408540634061405410a15492738453605265429042853275328132803282715431823142316521732153215021712042103210 box21110_8_gram20_run0_eq (run_from_eq row21110Orientation.signs 32 12 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a4957385654393429042 box21110_8_gram20_run32_eq (box21110_8_gram20_run64_eq))

def box21110_8_gram20 : Tree 12 := .close 76 0x40a8a8b6a05486baa6b8a8b6a690a490a8409640864086baa6b8a854a05484536052904285328032867182717621a690a490a0549273654393429042a4909640864085406340a054927384536052a495738565439342904295328532813280328271a05195408540634061405410a15492738453605265429042853275328132803282715431823142316521732153215021712042103210
private theorem box21110_8_gram20_checked : box21110_8_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box21110_8_gram20_run (by decide +kernel)

private def box21110_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram19_right.bind (run row21110Orientation.signs 32 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a051423176216521532150218640614021307120541042103210a49595739273807384536052654295328532753281327132b03282715431823142316521732153215021213071203210))).map Grid.toRows)
private def box21110_8_gram21_run0 : Option (Grid 12) := box21110_8_gram21_run0Rows.map Grid.ofRows
private theorem box21110_8_gram21_run0_eq : (box21110_8_gram19_right.bind (run row21110Orientation.signs 32 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a051423176216521532150218640614021307120541042103210a49595739273807384536052654295328532753281327132b03282715431823142316521732153215021213071203210)) = box21110_8_gram21_run0 := by decide +kernel

private def box21110_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_8_gram21_run0.bind (run row21110Orientation.signs 23 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a0514231762165215321))).map Grid.toRows)
private def box21110_8_gram21_run32 : Option (Grid 12) := box21110_8_gram21_run32Rows.map Grid.ofRows
private theorem box21110_8_gram21_run32_eq : (box21110_8_gram21_run0.bind (run row21110Orientation.signs 23 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a0514231762165215321)) = box21110_8_gram21_run32 := by decide +kernel

private theorem box21110_8_gram21_run : box21110_8_gram19_right.bind (run row21110Orientation.signs 55 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a051423176216521532150218640614021307120541042103210a49595739273807384536052654295328532753281327132b03282715431823142316521732153215021213071203210) = box21110_8_gram21_run32 :=
  run_from_eq row21110Orientation.signs 32 23 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a051423176216521532150218640614021307120541042103210a49595739273807384536052654295328532753281327132b03282715431823142316521732153215021213071203210 box21110_8_gram21_run0_eq (box21110_8_gram21_run32_eq)

def box21110_8_gram21 : Tree 12 := .close 55 0xa0b6b084a05460526521a690a490964061405410b486a054845360529042853286718271a051423176216521532150218640614021307120541042103210a49595739273807384536052654295328532753281327132b03282715431823142316521732153215021213071203210
private theorem box21110_8_gram21_checked : box21110_8_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box21110_8_gram21_run (by decide +kernel)

def box21110_8_gram19 : Tree 12 := .split 2 0x61406543 1 2 (92887774232686) box21110_8_gram20 box21110_8_gram21
private theorem box21110_8_gram19_checked : box21110_8_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram19_run box21110_8_gram19_left_eq box21110_8_gram19_right_eq box21110_8_gram20_checked box21110_8_gram21_checked

def box21110_8_gram17 : Tree 12 := .split 17 0x90419273913273212130712054103210927392537321502121307120321021303210 0 7 (147355578747246) box21110_8_gram18 box21110_8_gram19
private theorem box21110_8_gram17_checked : box21110_8_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_8_gram17_run box21110_8_gram17_left_eq box21110_8_gram17_right_eq box21110_8_gram18_checked box21110_8_gram19_checked

def box21110_8_gram5 : Tree 12 := .split 0 0x0 1 2 (82735117233001) box21110_8_gram6 box21110_8_gram17
theorem box21110_8_gram5_checked : box21110_8_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_8_gram5_run box21110_8_gram5_left_eq box21110_8_gram5_right_eq box21110_8_gram6_checked box21110_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
