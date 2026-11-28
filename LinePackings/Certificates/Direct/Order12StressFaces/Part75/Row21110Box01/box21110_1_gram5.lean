module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box01.Bounds

/-! # Gram checks for row 21110 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_1_gram5_run : box21110_1_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_1_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_1_gram4_left

private def box21110_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram4_left 0 0 1 2 (77388515797861) false).map Grid.toRows)
private def box21110_1_gram5_left : Option (Grid 12) := box21110_1_gram5_leftRows.map Grid.ofRows
private theorem box21110_1_gram5_left_eq : splitChild? row21110Orientation.signs box21110_1_gram4_left 0 0 1 2 (77388515797861) false = box21110_1_gram5_left := by decide +kernel

private def box21110_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram4_left 0 0 1 2 (77388515797861) true).map Grid.toRows)
private def box21110_1_gram5_right : Option (Grid 12) := box21110_1_gram5_rightRows.map Grid.ofRows
private theorem box21110_1_gram5_right_eq : splitChild? row21110Orientation.signs box21110_1_gram4_left 0 0 1 2 (77388515797861) true = box21110_1_gram5_right := by decide +kernel

private def box21110_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram5_left.bind (run row21110Orientation.signs 4 0x5410215353215021))).map Grid.toRows)
private def box21110_1_gram6_run0 : Option (Grid 12) := box21110_1_gram6_run0Rows.map Grid.ofRows
private theorem box21110_1_gram6_run0_eq : (box21110_1_gram5_left.bind (run row21110Orientation.signs 4 0x5410215353215021)) = box21110_1_gram6_run0 := by decide +kernel

private theorem box21110_1_gram6_run : box21110_1_gram5_left.bind (run row21110Orientation.signs 4 0x5410215353215021) = box21110_1_gram6_run0 :=
  box21110_1_gram6_run0_eq

private def box21110_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram6_run0 0 0 0 7 (144535541741983) false).map Grid.toRows)
private def box21110_1_gram6_left : Option (Grid 12) := box21110_1_gram6_leftRows.map Grid.ofRows
private theorem box21110_1_gram6_left_eq : splitChild? row21110Orientation.signs box21110_1_gram6_run0 0 0 0 7 (144535541741983) false = box21110_1_gram6_left := by decide +kernel

private def box21110_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram6_run0 0 0 0 7 (144535541741983) true).map Grid.toRows)
private def box21110_1_gram6_right : Option (Grid 12) := box21110_1_gram6_rightRows.map Grid.ofRows
private theorem box21110_1_gram6_right_eq : splitChild? row21110Orientation.signs box21110_1_gram6_run0 0 0 0 7 (144535541741983) true = box21110_1_gram6_right := by decide +kernel

private def box21110_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram6_left.bind (run row21110Orientation.signs 23 0x93709340734090766072769074909640907660529041762196407194915490549573745365437351745075207120))).map Grid.toRows)
private def box21110_1_gram7_run0 : Option (Grid 12) := box21110_1_gram7_run0Rows.map Grid.ofRows
private theorem box21110_1_gram7_run0_eq : (box21110_1_gram6_left.bind (run row21110Orientation.signs 23 0x93709340734090766072769074909640907660529041762196407194915490549573745365437351745075207120)) = box21110_1_gram7_run0 := by decide +kernel

private theorem box21110_1_gram7_run : box21110_1_gram6_left.bind (run row21110Orientation.signs 23 0x93709340734090766072769074909640907660529041762196407194915490549573745365437351745075207120) = box21110_1_gram7_run0 :=
  box21110_1_gram7_run0_eq

def box21110_1_gram7 : Tree 12 := .close 23 0x93709340734090766072769074909640907660529041762196407194915490549573745365437351745075207120
private theorem box21110_1_gram7_checked : box21110_1_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram7_run (by decide +kernel)

private theorem box21110_1_gram8_run : box21110_1_gram6_right.bind (run row21110Orientation.signs 0 0x0) = box21110_1_gram6_right :=
  run_from_zero row21110Orientation.signs 0 box21110_1_gram6_right

private def box21110_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram6_right 0 0 1 2 (61636226967628) false).map Grid.toRows)
private def box21110_1_gram8_left : Option (Grid 12) := box21110_1_gram8_leftRows.map Grid.ofRows
private theorem box21110_1_gram8_left_eq : splitChild? row21110Orientation.signs box21110_1_gram6_right 0 0 1 2 (61636226967628) false = box21110_1_gram8_left := by decide +kernel

private def box21110_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram6_right 0 0 1 2 (61636226967628) true).map Grid.toRows)
private def box21110_1_gram8_right : Option (Grid 12) := box21110_1_gram8_rightRows.map Grid.ofRows
private theorem box21110_1_gram8_right_eq : splitChild? row21110Orientation.signs box21110_1_gram6_right 0 0 1 2 (61636226967628) true = box21110_1_gram8_right := by decide +kernel

private def box21110_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram8_left.bind (run row21110Orientation.signs 18 0x209770949054957392737453924375324231732150217320712054102153325153215021))).map Grid.toRows)
private def box21110_1_gram9_run0 : Option (Grid 12) := box21110_1_gram9_run0Rows.map Grid.ofRows
private theorem box21110_1_gram9_run0_eq : (box21110_1_gram8_left.bind (run row21110Orientation.signs 18 0x209770949054957392737453924375324231732150217320712054102153325153215021)) = box21110_1_gram9_run0 := by decide +kernel

private theorem box21110_1_gram9_run : box21110_1_gram8_left.bind (run row21110Orientation.signs 18 0x209770949054957392737453924375324231732150217320712054102153325153215021) = box21110_1_gram9_run0 :=
  box21110_1_gram9_run0_eq

def box21110_1_gram9 : Tree 12 := .close 18 0x209770949054957392737453924375324231732150217320712054102153325153215021
private theorem box21110_1_gram9_checked : box21110_1_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram9_run (by decide +kernel)

private def box21110_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram8_right.bind (run row21110Orientation.signs 32 0x60a9a6b8a8b69076a854a05460728671a6907690a490964086409076a05460727621769096406140a4959072605295329041954054109154905495739273845365438532827176217321532150219240712042103210))).map Grid.toRows)
private def box21110_1_gram10_run0 : Option (Grid 12) := box21110_1_gram10_run0Rows.map Grid.ofRows
private theorem box21110_1_gram10_run0_eq : (box21110_1_gram8_right.bind (run row21110Orientation.signs 32 0x60a9a6b8a8b69076a854a05460728671a6907690a490964086409076a05460727621769096406140a4959072605295329041954054109154905495739273845365438532827176217321532150219240712042103210)) = box21110_1_gram10_run0 := by decide +kernel

private def box21110_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram10_run0.bind (run row21110Orientation.signs 11 0x60a9a6b8a8b69076a854a05460728671a6907690a490))).map Grid.toRows)
private def box21110_1_gram10_run32 : Option (Grid 12) := box21110_1_gram10_run32Rows.map Grid.ofRows
private theorem box21110_1_gram10_run32_eq : (box21110_1_gram10_run0.bind (run row21110Orientation.signs 11 0x60a9a6b8a8b69076a854a05460728671a6907690a490)) = box21110_1_gram10_run32 := by decide +kernel

private theorem box21110_1_gram10_run : box21110_1_gram8_right.bind (run row21110Orientation.signs 43 0x60a9a6b8a8b69076a854a05460728671a6907690a490964086409076a05460727621769096406140a4959072605295329041954054109154905495739273845365438532827176217321532150219240712042103210) = box21110_1_gram10_run32 :=
  run_from_eq row21110Orientation.signs 32 11 0x60a9a6b8a8b69076a854a05460728671a6907690a490964086409076a05460727621769096406140a4959072605295329041954054109154905495739273845365438532827176217321532150219240712042103210 box21110_1_gram10_run0_eq (box21110_1_gram10_run32_eq)

def box21110_1_gram10 : Tree 12 := .close 43 0x60a9a6b8a8b69076a854a05460728671a6907690a490964086409076a05460727621769096406140a4959072605295329041954054109154905495739273845365438532827176217321532150219240712042103210
private theorem box21110_1_gram10_checked : box21110_1_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box21110_1_gram10_run (by decide +kernel)

def box21110_1_gram8 : Tree 12 := .split 0 0x0 1 2 (61636226967628) box21110_1_gram9 box21110_1_gram10
private theorem box21110_1_gram8_checked : box21110_1_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram8_run box21110_1_gram8_left_eq box21110_1_gram8_right_eq box21110_1_gram9_checked box21110_1_gram10_checked

def box21110_1_gram6 : Tree 12 := .split 4 0x5410215353215021 0 7 (144535541741983) box21110_1_gram7 box21110_1_gram8
private theorem box21110_1_gram6_checked : box21110_1_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_1_gram6_run box21110_1_gram6_left_eq box21110_1_gram6_right_eq box21110_1_gram7_checked box21110_1_gram8_checked

private def box21110_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram5_right.bind (run row21110Orientation.signs 22 0x2130541042103210904182315321502121303210913284302130321092739253803273218230213071203210))).map Grid.toRows)
private def box21110_1_gram11_run0 : Option (Grid 12) := box21110_1_gram11_run0Rows.map Grid.ofRows
private theorem box21110_1_gram11_run0_eq : (box21110_1_gram5_right.bind (run row21110Orientation.signs 22 0x2130541042103210904182315321502121303210913284302130321092739253803273218230213071203210)) = box21110_1_gram11_run0 := by decide +kernel

private theorem box21110_1_gram11_run : box21110_1_gram5_right.bind (run row21110Orientation.signs 22 0x2130541042103210904182315321502121303210913284302130321092739253803273218230213071203210) = box21110_1_gram11_run0 :=
  box21110_1_gram11_run0_eq

private def box21110_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram11_run0 0 0 0 7 (144535541741983) false).map Grid.toRows)
private def box21110_1_gram11_left : Option (Grid 12) := box21110_1_gram11_leftRows.map Grid.ofRows
private theorem box21110_1_gram11_left_eq : splitChild? row21110Orientation.signs box21110_1_gram11_run0 0 0 0 7 (144535541741983) false = box21110_1_gram11_left := by decide +kernel

private def box21110_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram11_run0 0 0 0 7 (144535541741983) true).map Grid.toRows)
private def box21110_1_gram11_right : Option (Grid 12) := box21110_1_gram11_rightRows.map Grid.ofRows
private theorem box21110_1_gram11_right_eq : splitChild? row21110Orientation.signs box21110_1_gram11_run0 0 0 0 7 (144535541741983) true = box21110_1_gram11_right := by decide +kernel

private def box21110_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram11_left.bind (run row21110Orientation.signs 6 0x904393709073907273217120))).map Grid.toRows)
private def box21110_1_gram12_run0 : Option (Grid 12) := box21110_1_gram12_run0Rows.map Grid.ofRows
private theorem box21110_1_gram12_run0_eq : (box21110_1_gram11_left.bind (run row21110Orientation.signs 6 0x904393709073907273217120)) = box21110_1_gram12_run0 := by decide +kernel

private theorem box21110_1_gram12_run : box21110_1_gram11_left.bind (run row21110Orientation.signs 6 0x904393709073907273217120) = box21110_1_gram12_run0 :=
  box21110_1_gram12_run0_eq

def box21110_1_gram12 : Tree 12 := .close 6 0x904393709073907273217120
private theorem box21110_1_gram12_checked : box21110_1_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram12_run (by decide +kernel)

private def box21110_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram11_right.bind (run row21110Orientation.signs 32 0x864061406072843276217690964061409087654360729832813280328271762176909640a154607281327690964061409087a49598329532927360728271762173217120))).map Grid.toRows)
private def box21110_1_gram13_run0 : Option (Grid 12) := box21110_1_gram13_run0Rows.map Grid.ofRows
private theorem box21110_1_gram13_run0_eq : (box21110_1_gram11_right.bind (run row21110Orientation.signs 32 0x864061406072843276217690964061409087654360729832813280328271762176909640a154607281327690964061409087a49598329532927360728271762173217120)) = box21110_1_gram13_run0 := by decide +kernel

private def box21110_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram13_run0.bind (run row21110Orientation.signs 2 0x86406140))).map Grid.toRows)
private def box21110_1_gram13_run32 : Option (Grid 12) := box21110_1_gram13_run32Rows.map Grid.ofRows
private theorem box21110_1_gram13_run32_eq : (box21110_1_gram13_run0.bind (run row21110Orientation.signs 2 0x86406140)) = box21110_1_gram13_run32 := by decide +kernel

private theorem box21110_1_gram13_run : box21110_1_gram11_right.bind (run row21110Orientation.signs 34 0x864061406072843276217690964061409087654360729832813280328271762176909640a154607281327690964061409087a49598329532927360728271762173217120) = box21110_1_gram13_run32 :=
  run_from_eq row21110Orientation.signs 32 2 0x864061406072843276217690964061409087654360729832813280328271762176909640a154607281327690964061409087a49598329532927360728271762173217120 box21110_1_gram13_run0_eq (box21110_1_gram13_run32_eq)

private def box21110_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram13_run32 0 0 1 2 (87725499348041) false).map Grid.toRows)
private def box21110_1_gram13_left : Option (Grid 12) := box21110_1_gram13_leftRows.map Grid.ofRows
private theorem box21110_1_gram13_left_eq : splitChild? row21110Orientation.signs box21110_1_gram13_run32 0 0 1 2 (87725499348041) false = box21110_1_gram13_left := by decide +kernel

private def box21110_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_1_gram13_run32 0 0 1 2 (87725499348041) true).map Grid.toRows)
private def box21110_1_gram13_right : Option (Grid 12) := box21110_1_gram13_rightRows.map Grid.ofRows
private theorem box21110_1_gram13_right_eq : splitChild? row21110Orientation.signs box21110_1_gram13_run32 0 0 1 2 (87725499348041) true = box21110_1_gram13_right := by decide +kernel

private def box21110_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram13_left.bind (run row21110Orientation.signs 32 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453607290428532813286718271a0517690964086405410b4869076a495957392738453934295328532753281325431823176217321532150219240712042103210))).map Grid.toRows)
private def box21110_1_gram14_run0 : Option (Grid 12) := box21110_1_gram14_run0Rows.map Grid.ofRows
private theorem box21110_1_gram14_run0_eq : (box21110_1_gram13_left.bind (run row21110Orientation.signs 32 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453607290428532813286718271a0517690964086405410b4869076a495957392738453934295328532753281325431823176217321532150219240712042103210)) = box21110_1_gram14_run0 := by decide +kernel

private def box21110_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram14_run0.bind (run row21110Orientation.signs 16 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453))).map Grid.toRows)
private def box21110_1_gram14_run32 : Option (Grid 12) := box21110_1_gram14_run32Rows.map Grid.ofRows
private theorem box21110_1_gram14_run32_eq : (box21110_1_gram14_run0.bind (run row21110Orientation.signs 16 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453)) = box21110_1_gram14_run32 := by decide +kernel

private theorem box21110_1_gram14_run : box21110_1_gram13_left.bind (run row21110Orientation.signs 48 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453607290428532813286718271a0517690964086405410b4869076a495957392738453934295328532753281325431823176217321532150219240712042103210) = box21110_1_gram14_run32 :=
  run_from_eq row21110Orientation.signs 32 16 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453607290428532813286718271a0517690964086405410b4869076a495957392738453934295328532753281325431823176217321532150219240712042103210 box21110_1_gram14_run0_eq (box21110_1_gram14_run32_eq)

def box21110_1_gram14 : Tree 12 := .close 48 0xa0b6b084a054b08384536072853280328271a6907690a490b486b384a0548453607290428532813286718271a0517690964086405410b4869076a495957392738453934295328532753281325431823176217321532150219240712042103210
private theorem box21110_1_gram14_checked : box21110_1_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_1_gram14_run (by decide +kernel)

private def box21110_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram13_right.bind (run row21110Orientation.signs 32 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a4909640864085408240614021307120541042103210b486a0549273907380736052934284328132713286718271a05154318231423176216521732153215021213071203210))).map Grid.toRows)
private def box21110_1_gram15_run0 : Option (Grid 12) := box21110_1_gram15_run0Rows.map Grid.ofRows
private theorem box21110_1_gram15_run0_eq : (box21110_1_gram13_right.bind (run row21110Orientation.signs 32 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a4909640864085408240614021307120541042103210b486a0549273907380736052934284328132713286718271a05154318231423176216521732153215021213071203210)) = box21110_1_gram15_run0 := by decide +kernel

private def box21110_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_1_gram15_run0.bind (run row21110Orientation.signs 27 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a49096408640))).map Grid.toRows)
private def box21110_1_gram15_run32 : Option (Grid 12) := box21110_1_gram15_run32Rows.map Grid.ofRows
private theorem box21110_1_gram15_run32_eq : (box21110_1_gram15_run0.bind (run row21110Orientation.signs 27 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a49096408640)) = box21110_1_gram15_run32 := by decide +kernel

private theorem box21110_1_gram15_run : box21110_1_gram13_right.bind (run row21110Orientation.signs 59 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a4909640864085408240614021307120541042103210b486a0549273907380736052934284328132713286718271a05154318231423176216521732153215021213071203210) = box21110_1_gram15_run32 :=
  run_from_eq row21110Orientation.signs 32 27 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a4909640864085408240614021307120541042103210b486a0549273907380736052934284328132713286718271a05154318231423176216521732153215021213071203210 box21110_1_gram15_run0_eq (box21110_1_gram15_run32_eq)

def box21110_1_gram15 : Tree 12 := .close 59 0x40a9a4b8a0b6b096b486b9a5b584b084a854a05484536052904295328532b0328032867182717621652153215021a690a4909640864085408240614021307120541042103210b486a0549273907380736052934284328132713286718271a05154318231423176216521732153215021213071203210
private theorem box21110_1_gram15_checked : box21110_1_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box21110_1_gram15_run (by decide +kernel)

def box21110_1_gram13 : Tree 12 := .split 34 0x864061406072843276217690964061409087654360729832813280328271762176909640a154607281327690964061409087a49598329532927360728271762173217120 1 2 (87725499348041) box21110_1_gram14 box21110_1_gram15
private theorem box21110_1_gram13_checked : box21110_1_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram13_run box21110_1_gram13_left_eq box21110_1_gram13_right_eq box21110_1_gram14_checked box21110_1_gram15_checked

def box21110_1_gram11 : Tree 12 := .split 22 0x2130541042103210904182315321502121303210913284302130321092739253803273218230213071203210 0 7 (144535541741983) box21110_1_gram12 box21110_1_gram13
private theorem box21110_1_gram11_checked : box21110_1_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_1_gram11_run box21110_1_gram11_left_eq box21110_1_gram11_right_eq box21110_1_gram12_checked box21110_1_gram13_checked

def box21110_1_gram5 : Tree 12 := .split 0 0x0 1 2 (77388515797861) box21110_1_gram6 box21110_1_gram11
theorem box21110_1_gram5_checked : box21110_1_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_1_gram5_run box21110_1_gram5_left_eq box21110_1_gram5_right_eq box21110_1_gram6_checked box21110_1_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
