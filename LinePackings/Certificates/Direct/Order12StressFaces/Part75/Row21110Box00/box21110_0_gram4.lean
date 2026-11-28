module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box00.Bounds

/-! # Gram checks for row 21110 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21110_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram0_right.bind (run row21110Orientation.signs 5 0x21303210215321303210))).map Grid.toRows)
private def box21110_0_gram4_run0 : Option (Grid 12) := box21110_0_gram4_run0Rows.map Grid.ofRows
private theorem box21110_0_gram4_run0_eq : (box21110_0_gram0_right.bind (run row21110Orientation.signs 5 0x21303210215321303210)) = box21110_0_gram4_run0 := by decide +kernel

private theorem box21110_0_gram4_run : box21110_0_gram0_right.bind (run row21110Orientation.signs 5 0x21303210215321303210) = box21110_0_gram4_run0 :=
  box21110_0_gram4_run0_eq

private def box21110_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram4_run0 0 0 0 7 (164133209541530) false).map Grid.toRows)
private def box21110_0_gram4_left : Option (Grid 12) := box21110_0_gram4_leftRows.map Grid.ofRows
private theorem box21110_0_gram4_left_eq : splitChild? row21110Orientation.signs box21110_0_gram4_run0 0 0 0 7 (164133209541530) false = box21110_0_gram4_left := by decide +kernel

private def box21110_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram4_run0 0 0 0 7 (164133209541530) true).map Grid.toRows)
private def box21110_0_gram4_right : Option (Grid 12) := box21110_0_gram4_rightRows.map Grid.ofRows
private theorem box21110_0_gram4_right_eq : splitChild? row21110Orientation.signs box21110_0_gram4_run0 0 0 0 7 (164133209541530) true = box21110_0_gram4_right := by decide +kernel

private theorem box21110_0_gram5_run : box21110_0_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_0_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_0_gram4_left

private def box21110_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram4_left 0 0 1 2 (76634094981336) false).map Grid.toRows)
private def box21110_0_gram5_left : Option (Grid 12) := box21110_0_gram5_leftRows.map Grid.ofRows
private theorem box21110_0_gram5_left_eq : splitChild? row21110Orientation.signs box21110_0_gram4_left 0 0 1 2 (76634094981336) false = box21110_0_gram5_left := by decide +kernel

private def box21110_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram4_left 0 0 1 2 (76634094981336) true).map Grid.toRows)
private def box21110_0_gram5_right : Option (Grid 12) := box21110_0_gram5_rightRows.map Grid.ofRows
private theorem box21110_0_gram5_right_eq : splitChild? row21110Orientation.signs box21110_0_gram4_left 0 0 1 2 (76634094981336) true = box21110_0_gram5_right := by decide +kernel

private def box21110_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram5_left.bind (run row21110Orientation.signs 12 0x215365435321541032102153532150213210925321535321))).map Grid.toRows)
private def box21110_0_gram6_run0 : Option (Grid 12) := box21110_0_gram6_run0Rows.map Grid.ofRows
private theorem box21110_0_gram6_run0_eq : (box21110_0_gram5_left.bind (run row21110Orientation.signs 12 0x215365435321541032102153532150213210925321535321)) = box21110_0_gram6_run0 := by decide +kernel

private theorem box21110_0_gram6_run : box21110_0_gram5_left.bind (run row21110Orientation.signs 12 0x215365435321541032102153532150213210925321535321) = box21110_0_gram6_run0 :=
  box21110_0_gram6_run0_eq

private def box21110_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram6_run0 0 0 0 7 (144121154789572) false).map Grid.toRows)
private def box21110_0_gram6_left : Option (Grid 12) := box21110_0_gram6_leftRows.map Grid.ofRows
private theorem box21110_0_gram6_left_eq : splitChild? row21110Orientation.signs box21110_0_gram6_run0 0 0 0 7 (144121154789572) false = box21110_0_gram6_left := by decide +kernel

private def box21110_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram6_run0 0 0 0 7 (144121154789572) true).map Grid.toRows)
private def box21110_0_gram6_right : Option (Grid 12) := box21110_0_gram6_rightRows.map Grid.ofRows
private theorem box21110_0_gram6_right_eq : splitChild? row21110Orientation.signs box21110_0_gram6_run0 0 0 0 7 (144121154789572) true = box21110_0_gram6_right := by decide +kernel

private def box21110_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram6_left.bind (run row21110Orientation.signs 29 0x20979276907670947453907260727562926176909670927096409076904176219640614071949154905495739273745360527351745075207120))).map Grid.toRows)
private def box21110_0_gram7_run0 : Option (Grid 12) := box21110_0_gram7_run0Rows.map Grid.ofRows
private theorem box21110_0_gram7_run0_eq : (box21110_0_gram6_left.bind (run row21110Orientation.signs 29 0x20979276907670947453907260727562926176909670927096409076904176219640614071949154905495739273745360527351745075207120)) = box21110_0_gram7_run0 := by decide +kernel

private theorem box21110_0_gram7_run : box21110_0_gram6_left.bind (run row21110Orientation.signs 29 0x20979276907670947453907260727562926176909670927096409076904176219640614071949154905495739273745360527351745075207120) = box21110_0_gram7_run0 :=
  box21110_0_gram7_run0_eq

def box21110_0_gram7 : Tree 12 := .close 29 0x20979276907670947453907260727562926176909670927096409076904176219640614071949154905495739273745360527351745075207120
private theorem box21110_0_gram7_checked : box21110_0_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram7_run (by decide +kernel)

private theorem box21110_0_gram8_run : box21110_0_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_0_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_0_gram6_right

private def box21110_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram6_right 0 0 1 2 (60820908164538) false).map Grid.toRows)
private def box21110_0_gram8_left : Option (Grid 12) := box21110_0_gram8_leftRows.map Grid.ofRows
private theorem box21110_0_gram8_left_eq : splitChild? row21110Orientation.signs box21110_0_gram6_right 0 0 1 2 (60820908164538) false = box21110_0_gram8_left := by decide +kernel

private def box21110_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram6_right 0 0 1 2 (60820908164538) true).map Grid.toRows)
private def box21110_0_gram8_right : Option (Grid 12) := box21110_0_gram8_rightRows.map Grid.ofRows
private theorem box21110_0_gram8_right_eq : splitChild? row21110Orientation.signs box21110_0_gram6_right 0 0 1 2 (60820908164538) true = box21110_0_gram8_right := by decide +kernel

private def box21110_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram8_left.bind (run row21110Orientation.signs 16 0x2097905495739273924342317321532150212150752073207120541032515021))).map Grid.toRows)
private def box21110_0_gram9_run0 : Option (Grid 12) := box21110_0_gram9_run0Rows.map Grid.ofRows
private theorem box21110_0_gram9_run0_eq : (box21110_0_gram8_left.bind (run row21110Orientation.signs 16 0x2097905495739273924342317321532150212150752073207120541032515021)) = box21110_0_gram9_run0 := by decide +kernel

private theorem box21110_0_gram9_run : box21110_0_gram8_left.bind (run row21110Orientation.signs 16 0x2097905495739273924342317321532150212150752073207120541032515021) = box21110_0_gram9_run0 :=
  box21110_0_gram9_run0_eq

def box21110_0_gram9 : Tree 12 := .close 16 0x2097905495739273924342317321532150212150752073207120541032515021
private theorem box21110_0_gram9_checked : box21110_0_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram9_run (by decide +kernel)

private def box21110_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram8_right.bind (run row21110Orientation.signs 32 0xa8b6a85485738671a6907690a49073909640864093407340614090768475a054607276217690749096406140a49574539072605295329041954054109154957392736543803276217321532150219240712042103210))).map Grid.toRows)
private def box21110_0_gram10_run0 : Option (Grid 12) := box21110_0_gram10_run0Rows.map Grid.ofRows
private theorem box21110_0_gram10_run0_eq : (box21110_0_gram8_right.bind (run row21110Orientation.signs 32 0xa8b6a85485738671a6907690a49073909640864093407340614090768475a054607276217690749096406140a49574539072605295329041954054109154957392736543803276217321532150219240712042103210)) = box21110_0_gram10_run0 := by decide +kernel

private def box21110_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram10_run0.bind (run row21110Orientation.signs 11 0xa8b6a85485738671a6907690a4907390964086409340))).map Grid.toRows)
private def box21110_0_gram10_run32 : Option (Grid 12) := box21110_0_gram10_run32Rows.map Grid.ofRows
private theorem box21110_0_gram10_run32_eq : (box21110_0_gram10_run0.bind (run row21110Orientation.signs 11 0xa8b6a85485738671a6907690a4907390964086409340)) = box21110_0_gram10_run32 := by decide +kernel

private theorem box21110_0_gram10_run : box21110_0_gram8_right.bind (run row21110Orientation.signs 43 0xa8b6a85485738671a6907690a49073909640864093407340614090768475a054607276217690749096406140a49574539072605295329041954054109154957392736543803276217321532150219240712042103210) = box21110_0_gram10_run32 :=
  run_from_eq row21110Orientation.signs 32 11 0xa8b6a85485738671a6907690a49073909640864093407340614090768475a054607276217690749096406140a49574539072605295329041954054109154957392736543803276217321532150219240712042103210 box21110_0_gram10_run0_eq (box21110_0_gram10_run32_eq)

def box21110_0_gram10 : Tree 12 := .close 43 0xa8b6a85485738671a6907690a49073909640864093407340614090768475a054607276217690749096406140a49574539072605295329041954054109154957392736543803276217321532150219240712042103210
private theorem box21110_0_gram10_checked : box21110_0_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box21110_0_gram10_run (by decide +kernel)

def box21110_0_gram8 : Tree 12 := .split 0 0x0 1 2 (60820908164538) box21110_0_gram9 box21110_0_gram10
private theorem box21110_0_gram8_checked : box21110_0_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram8_run box21110_0_gram8_left_eq box21110_0_gram8_right_eq box21110_0_gram9_checked box21110_0_gram10_checked

def box21110_0_gram6 : Tree 12 := .split 12 0x215365435321541032102153532150213210925321535321 0 7 (144121154789572) box21110_0_gram7 box21110_0_gram8
private theorem box21110_0_gram6_checked : box21110_0_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_0_gram6_run box21110_0_gram6_left_eq box21110_0_gram6_right_eq box21110_0_gram7_checked box21110_0_gram8_checked

private def box21110_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram5_right.bind (run row21110Orientation.signs 19 0x9041823142319273913273218430213071203210927392538032827173215021213071203210))).map Grid.toRows)
private def box21110_0_gram11_run0 : Option (Grid 12) := box21110_0_gram11_run0Rows.map Grid.ofRows
private theorem box21110_0_gram11_run0_eq : (box21110_0_gram5_right.bind (run row21110Orientation.signs 19 0x9041823142319273913273218430213071203210927392538032827173215021213071203210)) = box21110_0_gram11_run0 := by decide +kernel

private theorem box21110_0_gram11_run : box21110_0_gram5_right.bind (run row21110Orientation.signs 19 0x9041823142319273913273218430213071203210927392538032827173215021213071203210) = box21110_0_gram11_run0 :=
  box21110_0_gram11_run0_eq

private def box21110_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram11_run0 0 0 0 7 (144121154789572) false).map Grid.toRows)
private def box21110_0_gram11_left : Option (Grid 12) := box21110_0_gram11_leftRows.map Grid.ofRows
private theorem box21110_0_gram11_left_eq : splitChild? row21110Orientation.signs box21110_0_gram11_run0 0 0 0 7 (144121154789572) false = box21110_0_gram11_left := by decide +kernel

private def box21110_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram11_run0 0 0 0 7 (144121154789572) true).map Grid.toRows)
private def box21110_0_gram11_right : Option (Grid 12) := box21110_0_gram11_rightRows.map Grid.ofRows
private theorem box21110_0_gram11_right_eq : splitChild? row21110Orientation.signs box21110_0_gram11_run0 0 0 0 7 (144121154789572) true = box21110_0_gram11_right := by decide +kernel

private def box21110_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram11_left.bind (run row21110Orientation.signs 6 0x904393709073907273217120))).map Grid.toRows)
private def box21110_0_gram12_run0 : Option (Grid 12) := box21110_0_gram12_run0Rows.map Grid.ofRows
private theorem box21110_0_gram12_run0_eq : (box21110_0_gram11_left.bind (run row21110Orientation.signs 6 0x904393709073907273217120)) = box21110_0_gram12_run0 := by decide +kernel

private theorem box21110_0_gram12_run : box21110_0_gram11_left.bind (run row21110Orientation.signs 6 0x904393709073907273217120) = box21110_0_gram12_run0 :=
  box21110_0_gram12_run0_eq

def box21110_0_gram12 : Tree 12 := .close 6 0x904393709073907273217120
private theorem box21110_0_gram12_checked : box21110_0_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram12_run (by decide +kernel)

private def box21110_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram11_right.bind (run row21110Orientation.signs 32 0x964086406140651060727690964060727690964060728432813280328271762176909640614060728132762176909640614090879273607298328271762173217120))).map Grid.toRows)
private def box21110_0_gram13_run0 : Option (Grid 12) := box21110_0_gram13_run0Rows.map Grid.ofRows
private theorem box21110_0_gram13_run0_eq : (box21110_0_gram11_right.bind (run row21110Orientation.signs 32 0x964086406140651060727690964060727690964060728432813280328271762176909640614060728132762176909640614090879273607298328271762173217120)) = box21110_0_gram13_run0 := by decide +kernel

private def box21110_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram13_run0.bind (run row21110Orientation.signs 1 0x9640))).map Grid.toRows)
private def box21110_0_gram13_run32 : Option (Grid 12) := box21110_0_gram13_run32Rows.map Grid.ofRows
private theorem box21110_0_gram13_run32_eq : (box21110_0_gram13_run0.bind (run row21110Orientation.signs 1 0x9640)) = box21110_0_gram13_run32 := by decide +kernel

private theorem box21110_0_gram13_run : box21110_0_gram11_right.bind (run row21110Orientation.signs 33 0x964086406140651060727690964060727690964060728432813280328271762176909640614060728132762176909640614090879273607298328271762173217120) = box21110_0_gram13_run32 :=
  run_from_eq row21110Orientation.signs 32 1 0x964086406140651060727690964060727690964060728432813280328271762176909640614060728132762176909640614090879273607298328271762173217120 box21110_0_gram13_run0_eq (box21110_0_gram13_run32_eq)

private def box21110_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram13_run32 0 0 1 2 (86996262226744) false).map Grid.toRows)
private def box21110_0_gram13_left : Option (Grid 12) := box21110_0_gram13_leftRows.map Grid.ofRows
private theorem box21110_0_gram13_left_eq : splitChild? row21110Orientation.signs box21110_0_gram13_run32 0 0 1 2 (86996262226744) false = box21110_0_gram13_left := by decide +kernel

private def box21110_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram13_run32 0 0 1 2 (86996262226744) true).map Grid.toRows)
private def box21110_0_gram13_right : Option (Grid 12) := box21110_0_gram13_rightRows.map Grid.ofRows
private theorem box21110_0_gram13_right_eq : splitChild? row21110Orientation.signs box21110_0_gram13_run32 0 0 1 2 (86996262226744) true = box21110_0_gram13_right := by decide +kernel

private def box21110_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram13_left.bind (run row21110Orientation.signs 32 0x40b880b6b096b486b9a5b584b084b0648453607295328532803286718271769096408640954085405410b48690769273843281328671827182314231762173215321502171203210))).map Grid.toRows)
private def box21110_0_gram14_run0 : Option (Grid 12) := box21110_0_gram14_run0Rows.map Grid.ofRows
private theorem box21110_0_gram14_run0_eq : (box21110_0_gram13_left.bind (run row21110Orientation.signs 32 0x40b880b6b096b486b9a5b584b084b0648453607295328532803286718271769096408640954085405410b48690769273843281328671827182314231762173215321502171203210)) = box21110_0_gram14_run0 := by decide +kernel

private def box21110_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram14_run0.bind (run row21110Orientation.signs 4 0x40b880b6b096b486))).map Grid.toRows)
private def box21110_0_gram14_run32 : Option (Grid 12) := box21110_0_gram14_run32Rows.map Grid.ofRows
private theorem box21110_0_gram14_run32_eq : (box21110_0_gram14_run0.bind (run row21110Orientation.signs 4 0x40b880b6b096b486)) = box21110_0_gram14_run32 := by decide +kernel

private theorem box21110_0_gram14_run : box21110_0_gram13_left.bind (run row21110Orientation.signs 36 0x40b880b6b096b486b9a5b584b084b0648453607295328532803286718271769096408640954085405410b48690769273843281328671827182314231762173215321502171203210) = box21110_0_gram14_run32 :=
  run_from_eq row21110Orientation.signs 32 4 0x40b880b6b096b486b9a5b584b084b0648453607295328532803286718271769096408640954085405410b48690769273843281328671827182314231762173215321502171203210 box21110_0_gram14_run0_eq (box21110_0_gram14_run32_eq)

def box21110_0_gram14 : Tree 12 := .close 36 0x40b880b6b096b486b9a5b584b084b0648453607295328532803286718271769096408640954085405410b48690769273843281328671827182314231762173215321502171203210
private theorem box21110_0_gram14_checked : box21110_0_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram14_run (by decide +kernel)

private def box21110_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram13_right.bind (run row21110Orientation.signs 32 0xb096b9a5b584b084b083845360529042953285328032827165215321502196409540854092408240614021307120541042103210b4869076b38492736052934284328132803286718271823142317621652173215021213071203210))).map Grid.toRows)
private def box21110_0_gram15_run0 : Option (Grid 12) := box21110_0_gram15_run0Rows.map Grid.ofRows
private theorem box21110_0_gram15_run0_eq : (box21110_0_gram13_right.bind (run row21110Orientation.signs 32 0xb096b9a5b584b084b083845360529042953285328032827165215321502196409540854092408240614021307120541042103210b4869076b38492736052934284328132803286718271823142317621652173215021213071203210)) = box21110_0_gram15_run0 := by decide +kernel

private def box21110_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram15_run0.bind (run row21110Orientation.signs 14 0xb096b9a5b584b084b083845360529042953285328032827165215321))).map Grid.toRows)
private def box21110_0_gram15_run32 : Option (Grid 12) := box21110_0_gram15_run32Rows.map Grid.ofRows
private theorem box21110_0_gram15_run32_eq : (box21110_0_gram15_run0.bind (run row21110Orientation.signs 14 0xb096b9a5b584b084b083845360529042953285328032827165215321)) = box21110_0_gram15_run32 := by decide +kernel

private theorem box21110_0_gram15_run : box21110_0_gram13_right.bind (run row21110Orientation.signs 46 0xb096b9a5b584b084b083845360529042953285328032827165215321502196409540854092408240614021307120541042103210b4869076b38492736052934284328132803286718271823142317621652173215021213071203210) = box21110_0_gram15_run32 :=
  run_from_eq row21110Orientation.signs 32 14 0xb096b9a5b584b084b083845360529042953285328032827165215321502196409540854092408240614021307120541042103210b4869076b38492736052934284328132803286718271823142317621652173215021213071203210 box21110_0_gram15_run0_eq (box21110_0_gram15_run32_eq)

def box21110_0_gram15 : Tree 12 := .close 46 0xb096b9a5b584b084b083845360529042953285328032827165215321502196409540854092408240614021307120541042103210b4869076b38492736052934284328132803286718271823142317621652173215021213071203210
private theorem box21110_0_gram15_checked : box21110_0_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box21110_0_gram15_run (by decide +kernel)

def box21110_0_gram13 : Tree 12 := .split 33 0x964086406140651060727690964060727690964060728432813280328271762176909640614060728132762176909640614090879273607298328271762173217120 1 2 (86996262226744) box21110_0_gram14 box21110_0_gram15
private theorem box21110_0_gram13_checked : box21110_0_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram13_run box21110_0_gram13_left_eq box21110_0_gram13_right_eq box21110_0_gram14_checked box21110_0_gram15_checked

def box21110_0_gram11 : Tree 12 := .split 19 0x9041823142319273913273218430213071203210927392538032827173215021213071203210 0 7 (144121154789572) box21110_0_gram12 box21110_0_gram13
private theorem box21110_0_gram11_checked : box21110_0_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram11_run box21110_0_gram11_left_eq box21110_0_gram11_right_eq box21110_0_gram12_checked box21110_0_gram13_checked

def box21110_0_gram5 : Tree 12 := .split 0 0x0 1 2 (76634094981336) box21110_0_gram6 box21110_0_gram11
private theorem box21110_0_gram5_checked : box21110_0_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_0_gram5_run box21110_0_gram5_left_eq box21110_0_gram5_right_eq box21110_0_gram6_checked box21110_0_gram11_checked

private theorem box21110_0_gram16_run : box21110_0_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_0_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_0_gram4_right

private def box21110_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram4_right 0 0 1 2 (76634094981336) false).map Grid.toRows)
private def box21110_0_gram16_left : Option (Grid 12) := box21110_0_gram16_leftRows.map Grid.ofRows
private theorem box21110_0_gram16_left_eq : splitChild? row21110Orientation.signs box21110_0_gram4_right 0 0 1 2 (76634094981336) false = box21110_0_gram16_left := by decide +kernel

private def box21110_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram4_right 0 0 1 2 (76634094981336) true).map Grid.toRows)
private def box21110_0_gram16_right : Option (Grid 12) := box21110_0_gram16_rightRows.map Grid.ofRows
private theorem box21110_0_gram16_right_eq : splitChild? row21110Orientation.signs box21110_0_gram4_right 0 0 1 2 (76634094981336) true = box21110_0_gram16_right := by decide +kernel

private def box21110_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram16_left.bind (run row21110Orientation.signs 7 0x5321541092532153532150213210))).map Grid.toRows)
private def box21110_0_gram17_run0 : Option (Grid 12) := box21110_0_gram17_run0Rows.map Grid.ofRows
private theorem box21110_0_gram17_run0_eq : (box21110_0_gram16_left.bind (run row21110Orientation.signs 7 0x5321541092532153532150213210)) = box21110_0_gram17_run0 := by decide +kernel

private theorem box21110_0_gram17_run : box21110_0_gram16_left.bind (run row21110Orientation.signs 7 0x5321541092532153532150213210) = box21110_0_gram17_run0 :=
  box21110_0_gram17_run0_eq

private def box21110_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram17_run0 0 0 0 7 (184145264293488) false).map Grid.toRows)
private def box21110_0_gram17_left : Option (Grid 12) := box21110_0_gram17_leftRows.map Grid.ofRows
private theorem box21110_0_gram17_left_eq : splitChild? row21110Orientation.signs box21110_0_gram17_run0 0 0 0 7 (184145264293488) false = box21110_0_gram17_left := by decide +kernel

private def box21110_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram17_run0 0 0 0 7 (184145264293488) true).map Grid.toRows)
private def box21110_0_gram17_right : Option (Grid 12) := box21110_0_gram17_rightRows.map Grid.ofRows
private theorem box21110_0_gram17_right_eq : splitChild? row21110Orientation.signs box21110_0_gram17_run0 0 0 0 7 (184145264293488) true = box21110_0_gram17_right := by decide +kernel

private def box21110_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram17_left.bind (run row21110Orientation.signs 6 0x634060526543634060526543))).map Grid.toRows)
private def box21110_0_gram18_run0 : Option (Grid 12) := box21110_0_gram18_run0Rows.map Grid.ofRows
private theorem box21110_0_gram18_run0_eq : (box21110_0_gram17_left.bind (run row21110Orientation.signs 6 0x634060526543634060526543)) = box21110_0_gram18_run0 := by decide +kernel

private theorem box21110_0_gram18_run : box21110_0_gram17_left.bind (run row21110Orientation.signs 6 0x634060526543634060526543) = box21110_0_gram18_run0 :=
  box21110_0_gram18_run0_eq

private def box21110_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram18_run0 0 0 1 2 (60820908164538) false).map Grid.toRows)
private def box21110_0_gram18_left : Option (Grid 12) := box21110_0_gram18_leftRows.map Grid.ofRows
private theorem box21110_0_gram18_left_eq : splitChild? row21110Orientation.signs box21110_0_gram18_run0 0 0 1 2 (60820908164538) false = box21110_0_gram18_left := by decide +kernel

private def box21110_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram18_run0 0 0 1 2 (60820908164538) true).map Grid.toRows)
private def box21110_0_gram18_right : Option (Grid 12) := box21110_0_gram18_rightRows.map Grid.ofRows
private theorem box21110_0_gram18_right_eq : splitChild? row21110Orientation.signs box21110_0_gram18_run0 0 0 1 2 (60820908164538) true = box21110_0_gram18_right := by decide +kernel

private def box21110_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram18_left.bind (run row21110Orientation.signs 32 0x86b1867176216140712061b8b1a5b175b765b584a1548453215365436352605265428532753281328671827142317621732153215021215061407520712054103210b486845342532153853281328671827132517621532150217120))).map Grid.toRows)
private def box21110_0_gram19_run0 : Option (Grid 12) := box21110_0_gram19_run0Rows.map Grid.ofRows
private theorem box21110_0_gram19_run0_eq : (box21110_0_gram18_left.bind (run row21110Orientation.signs 32 0x86b1867176216140712061b8b1a5b175b765b584a1548453215365436352605265428532753281328671827142317621732153215021215061407520712054103210b486845342532153853281328671827132517621532150217120)) = box21110_0_gram19_run0 := by decide +kernel

private def box21110_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram19_run0.bind (run row21110Orientation.signs 14 0x86b1867176216140712061b8b1a5b175b765b584a154845321536543))).map Grid.toRows)
private def box21110_0_gram19_run32 : Option (Grid 12) := box21110_0_gram19_run32Rows.map Grid.ofRows
private theorem box21110_0_gram19_run32_eq : (box21110_0_gram19_run0.bind (run row21110Orientation.signs 14 0x86b1867176216140712061b8b1a5b175b765b584a154845321536543)) = box21110_0_gram19_run32 := by decide +kernel

private theorem box21110_0_gram19_run : box21110_0_gram18_left.bind (run row21110Orientation.signs 46 0x86b1867176216140712061b8b1a5b175b765b584a1548453215365436352605265428532753281328671827142317621732153215021215061407520712054103210b486845342532153853281328671827132517621532150217120) = box21110_0_gram19_run32 :=
  run_from_eq row21110Orientation.signs 32 14 0x86b1867176216140712061b8b1a5b175b765b584a1548453215365436352605265428532753281328671827142317621732153215021215061407520712054103210b486845342532153853281328671827132517621532150217120 box21110_0_gram19_run0_eq (box21110_0_gram19_run32_eq)

def box21110_0_gram19 : Tree 12 := .close 46 0x86b1867176216140712061b8b1a5b175b765b584a1548453215365436352605265428532753281328671827142317621732153215021215061407520712054103210b486845342532153853281328671827132517621532150217120
private theorem box21110_0_gram19_checked : box21110_0_gram19.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram19_run (by decide +kernel)

private def box21110_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram18_right.bind (run row21110Orientation.signs 32 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a490964063406140907660528132827196409076654381328271a0519041762196406340614091769076a154a05492536052a45196405410908795736543983281328032827176217321532150219240712042103210))).map Grid.toRows)
private def box21110_0_gram20_run0 : Option (Grid 12) := box21110_0_gram20_run0Rows.map Grid.ofRows
private theorem box21110_0_gram20_run0_eq : (box21110_0_gram18_right.bind (run row21110Orientation.signs 32 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a490964063406140907660528132827196409076654381328271a0519041762196406340614091769076a154a05492536052a45196405410908795736543983281328032827176217321532150219240712042103210)) = box21110_0_gram20_run0 := by decide +kernel

private def box21110_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram20_run0.bind (run row21110Orientation.signs 32 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a4909640634061409076605281328271964090766543))).map Grid.toRows)
private def box21110_0_gram20_run32 : Option (Grid 12) := box21110_0_gram20_run32Rows.map Grid.ofRows
private theorem box21110_0_gram20_run32_eq : (box21110_0_gram20_run0.bind (run row21110Orientation.signs 32 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a4909640634061409076605281328271964090766543)) = box21110_0_gram20_run32 := by decide +kernel

private def box21110_0_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram20_run32.bind (run row21110Orientation.signs 11 0xa8b6a85484538671a690a4909640614086baa6b88697))).map Grid.toRows)
private def box21110_0_gram20_run64 : Option (Grid 12) := box21110_0_gram20_run64Rows.map Grid.ofRows
private theorem box21110_0_gram20_run64_eq : (box21110_0_gram20_run32.bind (run row21110Orientation.signs 11 0xa8b6a85484538671a690a4909640614086baa6b88697)) = box21110_0_gram20_run64 := by decide +kernel

private theorem box21110_0_gram20_run : box21110_0_gram18_right.bind (run row21110Orientation.signs 75 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a490964063406140907660528132827196409076654381328271a0519041762196406340614091769076a154a05492536052a45196405410908795736543983281328032827176217321532150219240712042103210) = box21110_0_gram20_run64 :=
  run_from_eq row21110Orientation.signs 32 43 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a490964063406140907660528132827196409076654381328271a0519041762196406340614091769076a154a05492536052a45196405410908795736543983281328032827176217321532150219240712042103210 box21110_0_gram20_run0_eq (run_from_eq row21110Orientation.signs 32 11 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a4909640634061409076605281328271964090766543 box21110_0_gram20_run32_eq (box21110_0_gram20_run64_eq))

def box21110_0_gram20 : Tree 12 := .close 75 0xa8b6a85484538671a690a4909640614086baa6b88697907685a4a854a0548453605298328532813286718271a690a49096409076a05492736543813282717621a490964063406140907660528132827196409076654381328271a0519041762196406340614091769076a154a05492536052a45196405410908795736543983281328032827176217321532150219240712042103210
private theorem box21110_0_gram20_checked : box21110_0_gram20.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box21110_0_gram20_run (by decide +kernel)

def box21110_0_gram18 : Tree 12 := .split 6 0x634060526543634060526543 1 2 (60820908164538) box21110_0_gram19 box21110_0_gram20
private theorem box21110_0_gram18_checked : box21110_0_gram18.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box21110_0_gram18_run box21110_0_gram18_left_eq box21110_0_gram18_right_eq box21110_0_gram19_checked box21110_0_gram20_checked

private def box21110_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram17_right.bind (run row21110Orientation.signs 3 0x813282717120))).map Grid.toRows)
private def box21110_0_gram21_run0 : Option (Grid 12) := box21110_0_gram21_run0Rows.map Grid.ofRows
private theorem box21110_0_gram21_run0_eq : (box21110_0_gram17_right.bind (run row21110Orientation.signs 3 0x813282717120)) = box21110_0_gram21_run0 := by decide +kernel

private theorem box21110_0_gram21_run : box21110_0_gram17_right.bind (run row21110Orientation.signs 3 0x813282717120) = box21110_0_gram21_run0 :=
  box21110_0_gram21_run0_eq

private def box21110_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram21_run0 0 0 1 2 (60820908164538) false).map Grid.toRows)
private def box21110_0_gram21_left : Option (Grid 12) := box21110_0_gram21_leftRows.map Grid.ofRows
private theorem box21110_0_gram21_left_eq : splitChild? row21110Orientation.signs box21110_0_gram21_run0 0 0 1 2 (60820908164538) false = box21110_0_gram21_left := by decide +kernel

private def box21110_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram21_run0 0 0 1 2 (60820908164538) true).map Grid.toRows)
private def box21110_0_gram21_right : Option (Grid 12) := box21110_0_gram21_rightRows.map Grid.ofRows
private theorem box21110_0_gram21_right_eq : splitChild? row21110Orientation.signs box21110_0_gram21_run0 0 0 1 2 (60820908164538) true = box21110_0_gram21_right := by decide +kernel

private def box21110_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram21_left.bind (run row21110Orientation.signs 11 0x84b6b485845385328671827132515431762153217120))).map Grid.toRows)
private def box21110_0_gram22_run0 : Option (Grid 12) := box21110_0_gram22_run0Rows.map Grid.ofRows
private theorem box21110_0_gram22_run0_eq : (box21110_0_gram21_left.bind (run row21110Orientation.signs 11 0x84b6b485845385328671827132515431762153217120)) = box21110_0_gram22_run0 := by decide +kernel

private theorem box21110_0_gram22_run : box21110_0_gram21_left.bind (run row21110Orientation.signs 11 0x84b6b485845385328671827132515431762153217120) = box21110_0_gram22_run0 :=
  box21110_0_gram22_run0_eq

def box21110_0_gram22 : Tree 12 := .close 11 0x84b6b485845385328671827132515431762153217120
private theorem box21110_0_gram22_checked : box21110_0_gram22.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram22_run (by decide +kernel)

private def box21110_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram21_right.bind (run row21110Orientation.signs 32 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584b281b486b1a5b175b5848532843281328671827186216140b486a15460528432813286718271a451541065437532813282714231762173215321502171203210))).map Grid.toRows)
private def box21110_0_gram23_run0 : Option (Grid 12) := box21110_0_gram23_run0Rows.map Grid.ofRows
private theorem box21110_0_gram23_run0_eq : (box21110_0_gram21_right.bind (run row21110Orientation.signs 32 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584b281b486b1a5b175b5848532843281328671827186216140b486a15460528432813286718271a451541065437532813282714231762173215321502171203210)) = box21110_0_gram23_run0 := by decide +kernel

private def box21110_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram23_run0.bind (run row21110Orientation.signs 22 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584))).map Grid.toRows)
private def box21110_0_gram23_run32 : Option (Grid 12) := box21110_0_gram23_run32Rows.map Grid.ofRows
private theorem box21110_0_gram23_run32_eq : (box21110_0_gram23_run0.bind (run row21110Orientation.signs 22 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584)) = box21110_0_gram23_run32 := by decide +kernel

private theorem box21110_0_gram23_run : box21110_0_gram21_right.bind (run row21110Orientation.signs 54 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584b281b486b1a5b175b5848532843281328671827186216140b486a15460528432813286718271a451541065437532813282714231762173215321502171203210) = box21110_0_gram23_run32 :=
  run_from_eq row21110Orientation.signs 32 22 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584b281b486b1a5b175b5848532843281328671827186216140b486a15460528432813286718271a451541065437532813282714231762173215321502171203210 box21110_0_gram23_run0_eq (box21110_0_gram23_run32_eq)

def box21110_0_gram23 : Tree 12 := .close 54 0xb253b382b35282b1b381b281b261b176b175b781b761b576b1758132b7818271b72176216521b1a5b175b584b281b486b1a5b175b5848532843281328671827186216140b486a15460528432813286718271a451541065437532813282714231762173215321502171203210
private theorem box21110_0_gram23_checked : box21110_0_gram23.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box21110_0_gram23_run (by decide +kernel)

def box21110_0_gram21 : Tree 12 := .split 3 0x813282717120 1 2 (60820908164538) box21110_0_gram22 box21110_0_gram23
private theorem box21110_0_gram21_checked : box21110_0_gram21.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram17_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram21_run box21110_0_gram21_left_eq box21110_0_gram21_right_eq box21110_0_gram22_checked box21110_0_gram23_checked

def box21110_0_gram17 : Tree 12 := .split 7 0x5321541092532153532150213210 0 7 (184145264293488) box21110_0_gram18 box21110_0_gram21
private theorem box21110_0_gram17_checked : box21110_0_gram17.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box21110_0_gram17_run box21110_0_gram17_left_eq box21110_0_gram17_right_eq box21110_0_gram18_checked box21110_0_gram21_checked

private def box21110_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram16_right.bind (run row21110Orientation.signs 12 0x614021304210321060526540213054103210502121303210))).map Grid.toRows)
private def box21110_0_gram24_run0 : Option (Grid 12) := box21110_0_gram24_run0Rows.map Grid.ofRows
private theorem box21110_0_gram24_run0_eq : (box21110_0_gram16_right.bind (run row21110Orientation.signs 12 0x614021304210321060526540213054103210502121303210)) = box21110_0_gram24_run0 := by decide +kernel

private theorem box21110_0_gram24_run : box21110_0_gram16_right.bind (run row21110Orientation.signs 12 0x614021304210321060526540213054103210502121303210) = box21110_0_gram24_run0 :=
  box21110_0_gram24_run0_eq

private def box21110_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram24_run0 0 0 0 7 (184145264293488) false).map Grid.toRows)
private def box21110_0_gram24_left : Option (Grid 12) := box21110_0_gram24_leftRows.map Grid.ofRows
private theorem box21110_0_gram24_left_eq : splitChild? row21110Orientation.signs box21110_0_gram24_run0 0 0 0 7 (184145264293488) false = box21110_0_gram24_left := by decide +kernel

private def box21110_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram24_run0 0 0 0 7 (184145264293488) true).map Grid.toRows)
private def box21110_0_gram24_right : Option (Grid 12) := box21110_0_gram24_rightRows.map Grid.ofRows
private theorem box21110_0_gram24_right_eq : splitChild? row21110Orientation.signs box21110_0_gram24_run0 0 0 0 7 (184145264293488) true = box21110_0_gram24_right := by decide +kernel

private def box21110_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram24_left.bind (run row21110Orientation.signs 7 0x9640908798328032827173207120))).map Grid.toRows)
private def box21110_0_gram25_run0 : Option (Grid 12) := box21110_0_gram25_run0Rows.map Grid.ofRows
private theorem box21110_0_gram25_run0_eq : (box21110_0_gram24_left.bind (run row21110Orientation.signs 7 0x9640908798328032827173207120)) = box21110_0_gram25_run0 := by decide +kernel

private theorem box21110_0_gram25_run : box21110_0_gram24_left.bind (run row21110Orientation.signs 7 0x9640908798328032827173207120) = box21110_0_gram25_run0 :=
  box21110_0_gram25_run0_eq

private def box21110_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram25_run0 0 0 1 2 (86996262226744) false).map Grid.toRows)
private def box21110_0_gram25_left : Option (Grid 12) := box21110_0_gram25_leftRows.map Grid.ofRows
private theorem box21110_0_gram25_left_eq : splitChild? row21110Orientation.signs box21110_0_gram25_run0 0 0 1 2 (86996262226744) false = box21110_0_gram25_left := by decide +kernel

private def box21110_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram25_run0 0 0 1 2 (86996262226744) true).map Grid.toRows)
private def box21110_0_gram25_right : Option (Grid 12) := box21110_0_gram25_rightRows.map Grid.ofRows
private theorem box21110_0_gram25_right_eq : splitChild? row21110Orientation.signs box21110_0_gram25_run0 0 0 1 2 (86996262226744) true = box21110_0_gram25_right := by decide +kernel

private def box21110_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram25_left.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052853284328132a49096409076a4956543a05176218021964095406340614054109076a154a0549573605265427532827154314231762173215321502171203210))).map Grid.toRows)
private def box21110_0_gram26_run0 : Option (Grid 12) := box21110_0_gram26_run0Rows.map Grid.ofRows
private theorem box21110_0_gram26_run0_eq : (box21110_0_gram25_left.bind (run row21110Orientation.signs 32 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052853284328132a49096409076a4956543a05176218021964095406340614054109076a154a0549573605265427532827154314231762173215321502171203210)) = box21110_0_gram26_run0 := by decide +kernel

private def box21110_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram26_run0.bind (run row21110Orientation.signs 14 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052))).map Grid.toRows)
private def box21110_0_gram26_run32 : Option (Grid 12) := box21110_0_gram26_run32Rows.map Grid.ofRows
private theorem box21110_0_gram26_run32_eq : (box21110_0_gram26_run0.bind (run row21110Orientation.signs 14 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052)) = box21110_0_gram26_run32 := by decide +kernel

private theorem box21110_0_gram26_run : box21110_0_gram25_left.bind (run row21110Orientation.signs 46 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052853284328132a49096409076a4956543a05176218021964095406340614054109076a154a0549573605265427532827154314231762173215321502171203210) = box21110_0_gram26_run32 :=
  run_from_eq row21110Orientation.signs 32 14 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052853284328132a49096409076a4956543a05176218021964095406340614054109076a154a0549573605265427532827154314231762173215321502171203210 box21110_0_gram26_run0_eq (box21110_0_gram26_run32_eq)

def box21110_0_gram26 : Tree 12 := .close 46 0x86baa6b8a8b6a85486717621a690a4909640864061409076a0546052853284328132a49096409076a4956543a05176218021964095406340614054109076a154a0549573605265427532827154314231762173215321502171203210
private theorem box21110_0_gram26_checked : box21110_0_gram26.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram26_run (by decide +kernel)

private def box21110_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram25_right.bind (run row21110Orientation.signs 32 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a05176216521732180215021964086406140213071205410421032109076a495a1549573927360526542953275328432813282715431423176217321532180215021213071203210))).map Grid.toRows)
private def box21110_0_gram27_run0 : Option (Grid 12) := box21110_0_gram27_run0Rows.map Grid.ofRows
private theorem box21110_0_gram27_run0_eq : (box21110_0_gram25_right.bind (run row21110Orientation.signs 32 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a05176216521732180215021964086406140213071205410421032109076a495a1549573927360526542953275328432813282715431423176217321532180215021213071203210)) = box21110_0_gram27_run0 := by decide +kernel

private def box21110_0_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram27_run0.bind (run row21110Orientation.signs 32 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a051762165217321))).map Grid.toRows)
private def box21110_0_gram27_run32 : Option (Grid 12) := box21110_0_gram27_run32Rows.map Grid.ofRows
private theorem box21110_0_gram27_run32_eq : (box21110_0_gram27_run0.bind (run row21110Orientation.signs 32 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a051762165217321)) = box21110_0_gram27_run32 := by decide +kernel

private def box21110_0_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram27_run32.bind (run row21110Orientation.signs 11 0xa0b6b0969076b9a5b584b084a0546052953285328432))).map Grid.toRows)
private def box21110_0_gram27_run64 : Option (Grid 12) := box21110_0_gram27_run64Rows.map Grid.ofRows
private theorem box21110_0_gram27_run64_eq : (box21110_0_gram27_run32.bind (run row21110Orientation.signs 11 0xa0b6b0969076b9a5b584b084a0546052953285328432)) = box21110_0_gram27_run64 := by decide +kernel

private theorem box21110_0_gram27_run : box21110_0_gram25_right.bind (run row21110Orientation.signs 75 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a05176216521732180215021964086406140213071205410421032109076a495a1549573927360526542953275328432813282715431423176217321532180215021213071203210) = box21110_0_gram27_run64 :=
  run_from_eq row21110Orientation.signs 32 43 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a05176216521732180215021964086406140213071205410421032109076a495a1549573927360526542953275328432813282715431423176217321532180215021213071203210 box21110_0_gram27_run0_eq (run_from_eq row21110Orientation.signs 32 11 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a051762165217321 box21110_0_gram27_run32_eq (box21110_0_gram27_run64_eq))

def box21110_0_gram27 : Tree 12 := .close 75 0xa0b6b0969076b9a5b584b084a0546052953285328432827142317621652153218021a690a490964095408540614021307120541042103210b4869076a05492736052934284328132b03286718271a05176216521732180215021964086406140213071205410421032109076a495a1549573927360526542953275328432813282715431423176217321532180215021213071203210
private theorem box21110_0_gram27_checked : box21110_0_gram27.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box21110_0_gram27_run (by decide +kernel)

def box21110_0_gram25 : Tree 12 := .split 7 0x9640908798328032827173207120 1 2 (86996262226744) box21110_0_gram26 box21110_0_gram27
private theorem box21110_0_gram25_checked : box21110_0_gram25.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box21110_0_gram25_run box21110_0_gram25_left_eq box21110_0_gram25_right_eq box21110_0_gram26_checked box21110_0_gram27_checked

private def box21110_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram24_right.bind (run row21110Orientation.signs 10 0x9087b48680439832843286718271762173207120))).map Grid.toRows)
private def box21110_0_gram28_run0 : Option (Grid 12) := box21110_0_gram28_run0Rows.map Grid.ofRows
private theorem box21110_0_gram28_run0_eq : (box21110_0_gram24_right.bind (run row21110Orientation.signs 10 0x9087b48680439832843286718271762173207120)) = box21110_0_gram28_run0 := by decide +kernel

private theorem box21110_0_gram28_run : box21110_0_gram24_right.bind (run row21110Orientation.signs 10 0x9087b48680439832843286718271762173207120) = box21110_0_gram28_run0 :=
  box21110_0_gram28_run0_eq

private def box21110_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram28_run0 0 0 1 2 (86996262226744) false).map Grid.toRows)
private def box21110_0_gram28_left : Option (Grid 12) := box21110_0_gram28_leftRows.map Grid.ofRows
private theorem box21110_0_gram28_left_eq : splitChild? row21110Orientation.signs box21110_0_gram28_run0 0 0 1 2 (86996262226744) false = box21110_0_gram28_left := by decide +kernel

private def box21110_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram28_run0 0 0 1 2 (86996262226744) true).map Grid.toRows)
private def box21110_0_gram28_right : Option (Grid 12) := box21110_0_gram28_rightRows.map Grid.ofRows
private theorem box21110_0_gram28_right_eq : splitChild? row21110Orientation.signs box21110_0_gram28_run0 0 0 1 2 (86996262226744) true = box21110_0_gram28_right := by decide +kernel

private def box21110_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram28_left.bind (run row21110Orientation.signs 32 0x42b6b485b28585b4b584b284853284328271b460b485b584b084b08385328432813280328271b486b38484328132867182717621802161405410b486605265428432813282715431423153215021712042103210))).map Grid.toRows)
private def box21110_0_gram29_run0 : Option (Grid 12) := box21110_0_gram29_run0Rows.map Grid.ofRows
private theorem box21110_0_gram29_run0_eq : (box21110_0_gram28_left.bind (run row21110Orientation.signs 32 0x42b6b485b28585b4b584b284853284328271b460b485b584b084b08385328432813280328271b486b38484328132867182717621802161405410b486605265428432813282715431423153215021712042103210)) = box21110_0_gram29_run0 := by decide +kernel

private def box21110_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram29_run0.bind (run row21110Orientation.signs 10 0x42b6b485b28585b4b584b284853284328271b460))).map Grid.toRows)
private def box21110_0_gram29_run32 : Option (Grid 12) := box21110_0_gram29_run32Rows.map Grid.ofRows
private theorem box21110_0_gram29_run32_eq : (box21110_0_gram29_run0.bind (run row21110Orientation.signs 10 0x42b6b485b28585b4b584b284853284328271b460)) = box21110_0_gram29_run32 := by decide +kernel

private theorem box21110_0_gram29_run : box21110_0_gram28_left.bind (run row21110Orientation.signs 42 0x42b6b485b28585b4b584b284853284328271b460b485b584b084b08385328432813280328271b486b38484328132867182717621802161405410b486605265428432813282715431423153215021712042103210) = box21110_0_gram29_run32 :=
  run_from_eq row21110Orientation.signs 32 10 0x42b6b485b28585b4b584b284853284328271b460b485b584b084b08385328432813280328271b486b38484328132867182717621802161405410b486605265428432813282715431423153215021712042103210 box21110_0_gram29_run0_eq (box21110_0_gram29_run32_eq)

def box21110_0_gram29 : Tree 12 := .close 42 0x42b6b485b28585b4b584b284853284328271b460b485b584b084b08385328432813280328271b486b38484328132867182717621802161405410b486605265428432813282715431423153215021712042103210
private theorem box21110_0_gram29_checked : box21110_0_gram29.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box21110_0_gram29_run (by decide +kernel)

private def box21110_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram28_right.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b083927380436052853284328132803282719041423176216521732153215021964061402130712054103210b48691769076b384967474536052654284328132867182715431423176215321502121307420712042103210))).map Grid.toRows)
private def box21110_0_gram30_run0 : Option (Grid 12) := box21110_0_gram30_run0Rows.map Grid.ofRows
private theorem box21110_0_gram30_run0_eq : (box21110_0_gram28_right.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b083927380436052853284328132803282719041423176216521732153215021964061402130712054103210b48691769076b384967474536052654284328132867182715431423176215321502121307420712042103210)) = box21110_0_gram30_run0 := by decide +kernel

private def box21110_0_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram30_run0.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b08392738043605285328432813280328271904142317621))).map Grid.toRows)
private def box21110_0_gram30_run32 : Option (Grid 12) := box21110_0_gram30_run32Rows.map Grid.ofRows
private theorem box21110_0_gram30_run32_eq : (box21110_0_gram30_run0.bind (run row21110Orientation.signs 32 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b08392738043605285328432813280328271904142317621)) = box21110_0_gram30_run32 := by decide +kernel

private def box21110_0_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_gram30_run32.bind (run row21110Orientation.signs 5 0xb0969076b9a5b584b084))).map Grid.toRows)
private def box21110_0_gram30_run64 : Option (Grid 12) := box21110_0_gram30_run64Rows.map Grid.ofRows
private theorem box21110_0_gram30_run64_eq : (box21110_0_gram30_run32.bind (run row21110Orientation.signs 5 0xb0969076b9a5b584b084)) = box21110_0_gram30_run64 := by decide +kernel

private theorem box21110_0_gram30_run : box21110_0_gram28_right.bind (run row21110Orientation.signs 69 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b083927380436052853284328132803282719041423176216521732153215021964061402130712054103210b48691769076b384967474536052654284328132867182715431423176215321502121307420712042103210) = box21110_0_gram30_run64 :=
  run_from_eq row21110Orientation.signs 32 37 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b083927380436052853284328132803282719041423176216521732153215021964061402130712054103210b48691769076b384967474536052654284328132867182715431423176215321502121307420712042103210 box21110_0_gram30_run0_eq (run_from_eq row21110Orientation.signs 32 5 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b08392738043605285328432813280328271904142317621 box21110_0_gram30_run32_eq (box21110_0_gram30_run64_eq))

def box21110_0_gram30 : Tree 12 := .close 69 0xb0969076b9a5b584b084b054605295328532843280328271762165215321b460964061404210321095ba9076b485b584b084b083927380436052853284328132803282719041423176216521732153215021964061402130712054103210b48691769076b384967474536052654284328132867182715431423176215321502121307420712042103210
private theorem box21110_0_gram30_checked : box21110_0_gram30.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box21110_0_gram30_run (by decide +kernel)

def box21110_0_gram28 : Tree 12 := .split 10 0x9087b48680439832843286718271762173207120 1 2 (86996262226744) box21110_0_gram29 box21110_0_gram30
private theorem box21110_0_gram28_checked : box21110_0_gram28.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram24_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram28_run box21110_0_gram28_left_eq box21110_0_gram28_right_eq box21110_0_gram29_checked box21110_0_gram30_checked

def box21110_0_gram24 : Tree 12 := .split 12 0x614021304210321060526540213054103210502121303210 0 7 (184145264293488) box21110_0_gram25 box21110_0_gram28
private theorem box21110_0_gram24_checked : box21110_0_gram24.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram24_run box21110_0_gram24_left_eq box21110_0_gram24_right_eq box21110_0_gram25_checked box21110_0_gram28_checked

def box21110_0_gram16 : Tree 12 := .split 0 0x0 1 2 (76634094981336) box21110_0_gram17 box21110_0_gram24
private theorem box21110_0_gram16_checked : box21110_0_gram16.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram16_run box21110_0_gram16_left_eq box21110_0_gram16_right_eq box21110_0_gram17_checked box21110_0_gram24_checked

def box21110_0_gram4 : Tree 12 := .split 5 0x21303210215321303210 0 7 (164133209541530) box21110_0_gram5 box21110_0_gram16
theorem box21110_0_gram4_checked : box21110_0_gram4.checkToFrom row21110Orientation.signs (fun _ => false) box21110_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21110_0_gram4_run box21110_0_gram4_left_eq box21110_0_gram4_right_eq box21110_0_gram5_checked box21110_0_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
