module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box02.Bounds

/-! # Gram checks for row 21110 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_2_gram5_run : box21110_2_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_2_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_2_gram4_left

private def box21110_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram4_left 0 0 1 2 (78145238835718) false).map Grid.toRows)
private def box21110_2_gram5_left : Option (Grid 12) := box21110_2_gram5_leftRows.map Grid.ofRows
private theorem box21110_2_gram5_left_eq : splitChild? row21110Orientation.signs box21110_2_gram4_left 0 0 1 2 (78145238835718) false = box21110_2_gram5_left := by decide +kernel

private def box21110_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram4_left 0 0 1 2 (78145238835718) true).map Grid.toRows)
private def box21110_2_gram5_right : Option (Grid 12) := box21110_2_gram5_rightRows.map Grid.ofRows
private theorem box21110_2_gram5_right_eq : splitChild? row21110Orientation.signs box21110_2_gram4_left 0 0 1 2 (78145238835718) true = box21110_2_gram5_right := by decide +kernel

private def box21110_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram5_left.bind (run row21110Orientation.signs 10 0x6543532121535321541032102153532150213210))).map Grid.toRows)
private def box21110_2_gram6_run0 : Option (Grid 12) := box21110_2_gram6_run0Rows.map Grid.ofRows
private theorem box21110_2_gram6_run0_eq : (box21110_2_gram5_left.bind (run row21110Orientation.signs 10 0x6543532121535321541032102153532150213210)) = box21110_2_gram6_run0 := by decide +kernel

private theorem box21110_2_gram6_run : box21110_2_gram5_left.bind (run row21110Orientation.signs 10 0x6543532121535321541032102153532150213210) = box21110_2_gram6_run0 :=
  box21110_2_gram6_run0_eq

private def box21110_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram6_run0 0 0 0 7 (144947237423639) false).map Grid.toRows)
private def box21110_2_gram6_left : Option (Grid 12) := box21110_2_gram6_leftRows.map Grid.ofRows
private theorem box21110_2_gram6_left_eq : splitChild? row21110Orientation.signs box21110_2_gram6_run0 0 0 0 7 (144947237423639) false = box21110_2_gram6_left := by decide +kernel

private def box21110_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram6_run0 0 0 0 7 (144947237423639) true).map Grid.toRows)
private def box21110_2_gram6_right : Option (Grid 12) := box21110_2_gram6_rightRows.map Grid.ofRows
private theorem box21110_2_gram6_right_eq : splitChild? row21110Orientation.signs box21110_2_gram6_run0 0 0 0 7 (144947237423639) true = box21110_2_gram6_right := by decide +kernel

private def box21110_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram6_left.bind (run row21110Orientation.signs 24 0x937093409076736460727690749096709640907690417621964061407194915490549573745360527351745075207120))).map Grid.toRows)
private def box21110_2_gram7_run0 : Option (Grid 12) := box21110_2_gram7_run0Rows.map Grid.ofRows
private theorem box21110_2_gram7_run0_eq : (box21110_2_gram6_left.bind (run row21110Orientation.signs 24 0x937093409076736460727690749096709640907690417621964061407194915490549573745360527351745075207120)) = box21110_2_gram7_run0 := by decide +kernel

private theorem box21110_2_gram7_run : box21110_2_gram6_left.bind (run row21110Orientation.signs 24 0x937093409076736460727690749096709640907690417621964061407194915490549573745360527351745075207120) = box21110_2_gram7_run0 :=
  box21110_2_gram7_run0_eq

def box21110_2_gram7 : Tree 12 := .close 24 0x937093409076736460727690749096709640907690417621964061407194915490549573745360527351745075207120
private theorem box21110_2_gram7_checked : box21110_2_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram7_run (by decide +kernel)

private def box21110_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram6_right.bind (run row21110Orientation.signs 12 0x634060526543634061406052654363406052654363406052))).map Grid.toRows)
private def box21110_2_gram8_run0 : Option (Grid 12) := box21110_2_gram8_run0Rows.map Grid.ofRows
private theorem box21110_2_gram8_run0_eq : (box21110_2_gram6_right.bind (run row21110Orientation.signs 12 0x634060526543634061406052654363406052654363406052)) = box21110_2_gram8_run0 := by decide +kernel

private theorem box21110_2_gram8_run : box21110_2_gram6_right.bind (run row21110Orientation.signs 12 0x634060526543634061406052654363406052654363406052) = box21110_2_gram8_run0 :=
  box21110_2_gram8_run0_eq

private def box21110_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram8_run0 0 0 1 2 (62454279568831) false).map Grid.toRows)
private def box21110_2_gram8_left : Option (Grid 12) := box21110_2_gram8_leftRows.map Grid.ofRows
private theorem box21110_2_gram8_left_eq : splitChild? row21110Orientation.signs box21110_2_gram8_run0 0 0 1 2 (62454279568831) false = box21110_2_gram8_left := by decide +kernel

private def box21110_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram8_run0 0 0 1 2 (62454279568831) true).map Grid.toRows)
private def box21110_2_gram8_right : Option (Grid 12) := box21110_2_gram8_rightRows.map Grid.ofRows
private theorem box21110_2_gram8_right_eq : splitChild? row21110Orientation.signs box21110_2_gram8_run0 0 0 1 2 (62454279568831) true = box21110_2_gram8_right := by decide +kernel

private def box21110_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram8_left.bind (run row21110Orientation.signs 22 0x2097907570949054957392737453924375324231732153215021954021307320712054102153325153215021))).map Grid.toRows)
private def box21110_2_gram9_run0 : Option (Grid 12) := box21110_2_gram9_run0Rows.map Grid.ofRows
private theorem box21110_2_gram9_run0_eq : (box21110_2_gram8_left.bind (run row21110Orientation.signs 22 0x2097907570949054957392737453924375324231732153215021954021307320712054102153325153215021)) = box21110_2_gram9_run0 := by decide +kernel

private theorem box21110_2_gram9_run : box21110_2_gram8_left.bind (run row21110Orientation.signs 22 0x2097907570949054957392737453924375324231732153215021954021307320712054102153325153215021) = box21110_2_gram9_run0 :=
  box21110_2_gram9_run0_eq

def box21110_2_gram9 : Tree 12 := .close 22 0x2097907570949054957392737453924375324231732153215021954021307320712054102153325153215021
private theorem box21110_2_gram9_checked : box21110_2_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram9_run (by decide +kernel)

private def box21110_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram8_right.bind (run row21110Orientation.signs 32 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a05460727462a05176217690964061409076a495a15460529642953290419640954054109154905495739273845365438571423176217321532150219240712042103210))).map Grid.toRows)
private def box21110_2_gram10_run0 : Option (Grid 12) := box21110_2_gram10_run0Rows.map Grid.ofRows
private theorem box21110_2_gram10_run0_eq : (box21110_2_gram8_right.bind (run row21110Orientation.signs 32 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a05460727462a05176217690964061409076a495a15460529642953290419640954054109154905495739273845365438571423176217321532150219240712042103210)) = box21110_2_gram10_run0 := by decide +kernel

private def box21110_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram10_run0.bind (run row21110Orientation.signs 29 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a0546072))).map Grid.toRows)
private def box21110_2_gram10_run32 : Option (Grid 12) := box21110_2_gram10_run32Rows.map Grid.ofRows
private theorem box21110_2_gram10_run32_eq : (box21110_2_gram10_run0.bind (run row21110Orientation.signs 29 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a0546072)) = box21110_2_gram10_run32 := by decide +kernel

private theorem box21110_2_gram10_run : box21110_2_gram8_right.bind (run row21110Orientation.signs 61 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a05460727462a05176217690964061409076a495a15460529642953290419640954054109154905495739273845365438571423176217321532150219240712042103210) = box21110_2_gram10_run32 :=
  run_from_eq row21110Orientation.signs 32 29 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a05460727462a05176217690964061409076a495a15460529642953290419640954054109154905495739273845365438571423176217321532150219240712042103210 box21110_2_gram10_run0_eq (box21110_2_gram10_run32_eq)

def box21110_2_gram10 : Tree 12 := .close 61 0xa8b6a854845385328271a690a4909640864086baa6b8a8b690768475a854a054607286717621a6907690a49074909640864061409076a05460727462a05176217690964061409076a495a15460529642953290419640954054109154905495739273845365438571423176217321532150219240712042103210
private theorem box21110_2_gram10_checked : box21110_2_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box21110_2_gram10_run (by decide +kernel)

def box21110_2_gram8 : Tree 12 := .split 12 0x634060526543634061406052654363406052654363406052 1 2 (62454279568831) box21110_2_gram9 box21110_2_gram10
private theorem box21110_2_gram8_checked : box21110_2_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram8_run box21110_2_gram8_left_eq box21110_2_gram8_right_eq box21110_2_gram9_checked box21110_2_gram10_checked

def box21110_2_gram6 : Tree 12 := .split 10 0x6543532121535321541032102153532150213210 0 7 (144947237423639) box21110_2_gram7 box21110_2_gram8
private theorem box21110_2_gram6_checked : box21110_2_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_2_gram6_run box21110_2_gram6_left_eq box21110_2_gram6_right_eq box21110_2_gram7_checked box21110_2_gram8_checked

private def box21110_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram5_right.bind (run row21110Orientation.signs 16 0x2130541032109041502121303210913221303210927392537321213071203210))).map Grid.toRows)
private def box21110_2_gram11_run0 : Option (Grid 12) := box21110_2_gram11_run0Rows.map Grid.ofRows
private theorem box21110_2_gram11_run0_eq : (box21110_2_gram5_right.bind (run row21110Orientation.signs 16 0x2130541032109041502121303210913221303210927392537321213071203210)) = box21110_2_gram11_run0 := by decide +kernel

private theorem box21110_2_gram11_run : box21110_2_gram5_right.bind (run row21110Orientation.signs 16 0x2130541032109041502121303210913221303210927392537321213071203210) = box21110_2_gram11_run0 :=
  box21110_2_gram11_run0_eq

private def box21110_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram11_run0 0 0 0 7 (144947237423639) false).map Grid.toRows)
private def box21110_2_gram11_left : Option (Grid 12) := box21110_2_gram11_leftRows.map Grid.ofRows
private theorem box21110_2_gram11_left_eq : splitChild? row21110Orientation.signs box21110_2_gram11_run0 0 0 0 7 (144947237423639) false = box21110_2_gram11_left := by decide +kernel

private def box21110_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram11_run0 0 0 0 7 (144947237423639) true).map Grid.toRows)
private def box21110_2_gram11_right : Option (Grid 12) := box21110_2_gram11_rightRows.map Grid.ofRows
private theorem box21110_2_gram11_right_eq : splitChild? row21110Orientation.signs box21110_2_gram11_run0 0 0 0 7 (144947237423639) true = box21110_2_gram11_right := by decide +kernel

private def box21110_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram11_left.bind (run row21110Orientation.signs 7 0x9073904393709073907273217120))).map Grid.toRows)
private def box21110_2_gram12_run0 : Option (Grid 12) := box21110_2_gram12_run0Rows.map Grid.ofRows
private theorem box21110_2_gram12_run0_eq : (box21110_2_gram11_left.bind (run row21110Orientation.signs 7 0x9073904393709073907273217120)) = box21110_2_gram12_run0 := by decide +kernel

private theorem box21110_2_gram12_run : box21110_2_gram11_left.bind (run row21110Orientation.signs 7 0x9073904393709073907273217120) = box21110_2_gram12_run0 :=
  box21110_2_gram12_run0_eq

def box21110_2_gram12 : Tree 12 := .close 7 0x9073904393709073907273217120
private theorem box21110_2_gram12_checked : box21110_2_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram12_run (by decide +kernel)

private def box21110_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram11_right.bind (run row21110Orientation.signs 6 0x927365438132827173217120))).map Grid.toRows)
private def box21110_2_gram13_run0 : Option (Grid 12) := box21110_2_gram13_run0Rows.map Grid.ofRows
private theorem box21110_2_gram13_run0_eq : (box21110_2_gram11_right.bind (run row21110Orientation.signs 6 0x927365438132827173217120)) = box21110_2_gram13_run0 := by decide +kernel

private theorem box21110_2_gram13_run : box21110_2_gram11_right.bind (run row21110Orientation.signs 6 0x927365438132827173217120) = box21110_2_gram13_run0 :=
  box21110_2_gram13_run0_eq

private def box21110_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram13_run0 0 0 1 2 (88456779969251) false).map Grid.toRows)
private def box21110_2_gram13_left : Option (Grid 12) := box21110_2_gram13_leftRows.map Grid.ofRows
private theorem box21110_2_gram13_left_eq : splitChild? row21110Orientation.signs box21110_2_gram13_run0 0 0 1 2 (88456779969251) false = box21110_2_gram13_left := by decide +kernel

private def box21110_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_2_gram13_run0 0 0 1 2 (88456779969251) true).map Grid.toRows)
private def box21110_2_gram13_right : Option (Grid 12) := box21110_2_gram13_rightRows.map Grid.ofRows
private theorem box21110_2_gram13_right_eq : splitChild? row21110Orientation.signs box21110_2_gram13_run0 0 0 1 2 (88456779969251) true = box21110_2_gram13_right := by decide +kernel

private def box21110_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram13_left.bind (run row21110Orientation.signs 32 0x54a8a8b68453853286718271a6907690a4909640864085406140a0548453607290428532813280328271a051769096405410a495a154957392736052654293429042953275328132827154318231423176217321532150219240712042103210))).map Grid.toRows)
private def box21110_2_gram14_run0 : Option (Grid 12) := box21110_2_gram14_run0Rows.map Grid.ofRows
private theorem box21110_2_gram14_run0_eq : (box21110_2_gram13_left.bind (run row21110Orientation.signs 32 0x54a8a8b68453853286718271a6907690a4909640864085406140a0548453607290428532813280328271a051769096405410a495a154957392736052654293429042953275328132827154318231423176217321532150219240712042103210)) = box21110_2_gram14_run0 := by decide +kernel

private def box21110_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram14_run0.bind (run row21110Orientation.signs 16 0x54a8a8b68453853286718271a6907690a4909640864085406140a05484536072))).map Grid.toRows)
private def box21110_2_gram14_run32 : Option (Grid 12) := box21110_2_gram14_run32Rows.map Grid.ofRows
private theorem box21110_2_gram14_run32_eq : (box21110_2_gram14_run0.bind (run row21110Orientation.signs 16 0x54a8a8b68453853286718271a6907690a4909640864085406140a05484536072)) = box21110_2_gram14_run32 := by decide +kernel

private theorem box21110_2_gram14_run : box21110_2_gram13_left.bind (run row21110Orientation.signs 48 0x54a8a8b68453853286718271a6907690a4909640864085406140a0548453607290428532813280328271a051769096405410a495a154957392736052654293429042953275328132827154318231423176217321532150219240712042103210) = box21110_2_gram14_run32 :=
  run_from_eq row21110Orientation.signs 32 16 0x54a8a8b68453853286718271a6907690a4909640864085406140a0548453607290428532813280328271a051769096405410a495a154957392736052654293429042953275328132827154318231423176217321532150219240712042103210 box21110_2_gram14_run0_eq (box21110_2_gram14_run32_eq)

def box21110_2_gram14 : Tree 12 := .close 48 0x54a8a8b68453853286718271a6907690a4909640864085406140a0548453607290428532813280328271a051769096405410a495a154957392736052654293429042953275328132827154318231423176217321532150219240712042103210
private theorem box21110_2_gram14_checked : box21110_2_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_2_gram14_run (by decide +kernel)

private def box21110_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram13_right.bind (run row21110Orientation.signs 32 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a49595739273807360526542934295327532843281327132543182317321532150212130712042103210))).map Grid.toRows)
private def box21110_2_gram15_run0 : Option (Grid 12) := box21110_2_gram15_run0Rows.map Grid.ofRows
private theorem box21110_2_gram15_run0_eq : (box21110_2_gram13_right.bind (run row21110Orientation.signs 32 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a49595739273807360526542934295327532843281327132543182317321532150212130712042103210)) = box21110_2_gram15_run0 := by decide +kernel

private def box21110_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_2_gram15_run0.bind (run row21110Orientation.signs 7 0x54a9a4b8b486a854845395328532))).map Grid.toRows)
private def box21110_2_gram15_run32 : Option (Grid 12) := box21110_2_gram15_run32Rows.map Grid.ofRows
private theorem box21110_2_gram15_run32_eq : (box21110_2_gram15_run0.bind (run row21110Orientation.signs 7 0x54a9a4b8b486a854845395328532)) = box21110_2_gram15_run32 := by decide +kernel

private theorem box21110_2_gram15_run : box21110_2_gram13_right.bind (run row21110Orientation.signs 39 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a49595739273807360526542934295327532843281327132543182317321532150212130712042103210) = box21110_2_gram15_run32 :=
  run_from_eq row21110Orientation.signs 32 7 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a49595739273807360526542934295327532843281327132543182317321532150212130712042103210 box21110_2_gram15_run0_eq (box21110_2_gram15_run32_eq)

def box21110_2_gram15 : Tree 12 := .close 39 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a49595739273807360526542934295327532843281327132543182317321532150212130712042103210
private theorem box21110_2_gram15_checked : box21110_2_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box21110_2_gram15_run (by decide +kernel)

def box21110_2_gram13 : Tree 12 := .split 6 0x927365438132827173217120 1 2 (88456779969251) box21110_2_gram14 box21110_2_gram15
private theorem box21110_2_gram13_checked : box21110_2_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram13_run box21110_2_gram13_left_eq box21110_2_gram13_right_eq box21110_2_gram14_checked box21110_2_gram15_checked

def box21110_2_gram11 : Tree 12 := .split 16 0x2130541032109041502121303210913221303210927392537321213071203210 0 7 (144947237423639) box21110_2_gram12 box21110_2_gram13
private theorem box21110_2_gram11_checked : box21110_2_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_2_gram11_run box21110_2_gram11_left_eq box21110_2_gram11_right_eq box21110_2_gram12_checked box21110_2_gram13_checked

def box21110_2_gram5 : Tree 12 := .split 0 0x0 1 2 (78145238835718) box21110_2_gram6 box21110_2_gram11
theorem box21110_2_gram5_checked : box21110_2_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_2_gram5_run box21110_2_gram5_left_eq box21110_2_gram5_right_eq box21110_2_gram6_checked box21110_2_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
