module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Box03.Bounds

/-! # Gram checks for row 21110 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21110_3_gram5_run : box21110_3_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_3_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_3_gram4_left

private def box21110_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram4_left 0 0 1 2 (78904284305223) false).map Grid.toRows)
private def box21110_3_gram5_left : Option (Grid 12) := box21110_3_gram5_leftRows.map Grid.ofRows
private theorem box21110_3_gram5_left_eq : splitChild? row21110Orientation.signs box21110_3_gram4_left 0 0 1 2 (78904284305223) false = box21110_3_gram5_left := by decide +kernel

private def box21110_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram4_left 0 0 1 2 (78904284305223) true).map Grid.toRows)
private def box21110_3_gram5_right : Option (Grid 12) := box21110_3_gram5_rightRows.map Grid.ofRows
private theorem box21110_3_gram5_right_eq : splitChild? row21110Orientation.signs box21110_3_gram4_left 0 0 1 2 (78904284305223) true = box21110_3_gram5_right := by decide +kernel

private def box21110_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram5_left.bind (run row21110Orientation.signs 13 0x6052532121536543532154103210215353215021321021535321))).map Grid.toRows)
private def box21110_3_gram6_run0 : Option (Grid 12) := box21110_3_gram6_run0Rows.map Grid.ofRows
private theorem box21110_3_gram6_run0_eq : (box21110_3_gram5_left.bind (run row21110Orientation.signs 13 0x6052532121536543532154103210215353215021321021535321)) = box21110_3_gram6_run0 := by decide +kernel

private theorem box21110_3_gram6_run : box21110_3_gram5_left.bind (run row21110Orientation.signs 13 0x6052532121536543532154103210215353215021321021535321) = box21110_3_gram6_run0 :=
  box21110_3_gram6_run0_eq

private def box21110_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram6_run0 0 0 0 7 (145356154326501) false).map Grid.toRows)
private def box21110_3_gram6_left : Option (Grid 12) := box21110_3_gram6_leftRows.map Grid.ofRows
private theorem box21110_3_gram6_left_eq : splitChild? row21110Orientation.signs box21110_3_gram6_run0 0 0 0 7 (145356154326501) false = box21110_3_gram6_left := by decide +kernel

private def box21110_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram6_run0 0 0 0 7 (145356154326501) true).map Grid.toRows)
private def box21110_3_gram6_right : Option (Grid 12) := box21110_3_gram6_rightRows.map Grid.ofRows
private theorem box21110_3_gram6_right_eq : splitChild? row21110Orientation.signs box21110_3_gram6_run0 0 0 0 7 (145356154326501) true = box21110_3_gram6_right := by decide +kernel

private def box21110_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram6_left.bind (run row21110Orientation.signs 31 0x9372926173903290937092709640934061409076736492736072734176907490964090767621964061409275719491549054957374537351745075207120))).map Grid.toRows)
private def box21110_3_gram7_run0 : Option (Grid 12) := box21110_3_gram7_run0Rows.map Grid.ofRows
private theorem box21110_3_gram7_run0_eq : (box21110_3_gram6_left.bind (run row21110Orientation.signs 31 0x9372926173903290937092709640934061409076736492736072734176907490964090767621964061409275719491549054957374537351745075207120)) = box21110_3_gram7_run0 := by decide +kernel

private theorem box21110_3_gram7_run : box21110_3_gram6_left.bind (run row21110Orientation.signs 31 0x9372926173903290937092709640934061409076736492736072734176907490964090767621964061409275719491549054957374537351745075207120) = box21110_3_gram7_run0 :=
  box21110_3_gram7_run0_eq

def box21110_3_gram7 : Tree 12 := .close 31 0x9372926173903290937092709640934061409076736492736072734176907490964090767621964061409275719491549054957374537351745075207120
private theorem box21110_3_gram7_checked : box21110_3_gram7.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram7_run (by decide +kernel)

private def box21110_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram6_right.bind (run row21110Orientation.signs 14 0x63406052654363406140605265436340605265436340605265436340))).map Grid.toRows)
private def box21110_3_gram8_run0 : Option (Grid 12) := box21110_3_gram8_run0Rows.map Grid.ofRows
private theorem box21110_3_gram8_run0_eq : (box21110_3_gram6_right.bind (run row21110Orientation.signs 14 0x63406052654363406140605265436340605265436340605265436340)) = box21110_3_gram8_run0 := by decide +kernel

private theorem box21110_3_gram8_run : box21110_3_gram6_right.bind (run row21110Orientation.signs 14 0x63406052654363406140605265436340605265436340605265436340) = box21110_3_gram8_run0 :=
  box21110_3_gram8_run0_eq

private def box21110_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram8_run0 0 0 1 2 (63275064949247) false).map Grid.toRows)
private def box21110_3_gram8_left : Option (Grid 12) := box21110_3_gram8_leftRows.map Grid.ofRows
private theorem box21110_3_gram8_left_eq : splitChild? row21110Orientation.signs box21110_3_gram8_run0 0 0 1 2 (63275064949247) false = box21110_3_gram8_left := by decide +kernel

private def box21110_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram8_run0 0 0 1 2 (63275064949247) true).map Grid.toRows)
private def box21110_3_gram8_right : Option (Grid 12) := box21110_3_gram8_rightRows.map Grid.ofRows
private theorem box21110_3_gram8_right_eq : splitChild? row21110Orientation.signs box21110_3_gram8_run0 0 0 1 2 (63275064949247) true = box21110_3_gram8_right := by decide +kernel

private def box21110_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram8_left.bind (run row21110Orientation.signs 26 0x20977094905495739273745392439372753290415431423173215321502192402130732071204210321091542153325154315321))).map Grid.toRows)
private def box21110_3_gram9_run0 : Option (Grid 12) := box21110_3_gram9_run0Rows.map Grid.ofRows
private theorem box21110_3_gram9_run0_eq : (box21110_3_gram8_left.bind (run row21110Orientation.signs 26 0x20977094905495739273745392439372753290415431423173215321502192402130732071204210321091542153325154315321)) = box21110_3_gram9_run0 := by decide +kernel

private theorem box21110_3_gram9_run : box21110_3_gram8_left.bind (run row21110Orientation.signs 26 0x20977094905495739273745392439372753290415431423173215321502192402130732071204210321091542153325154315321) = box21110_3_gram9_run0 :=
  box21110_3_gram9_run0_eq

def box21110_3_gram9 : Tree 12 := .close 26 0x20977094905495739273745392439372753290415431423173215321502192402130732071204210321091542153325154315321
private theorem box21110_3_gram9_checked : box21110_3_gram9.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram9_run (by decide +kernel)

private def box21110_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram8_right.bind (run row21110Orientation.signs 32 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640634061409076a495a154605296429532904196409540541091549054957392738453654385327532803282715431423176217321532150219240712042103210))).map Grid.toRows)
private def box21110_3_gram10_run0 : Option (Grid 12) := box21110_3_gram10_run0Rows.map Grid.ofRows
private theorem box21110_3_gram10_run0_eq : (box21110_3_gram8_right.bind (run row21110Orientation.signs 32 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640634061409076a495a154605296429532904196409540541091549054957392738453654385327532803282715431423176217321532150219240712042103210)) = box21110_3_gram10_run0 := by decide +kernel

private def box21110_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram10_run0.bind (run row21110Orientation.signs 32 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640))).map Grid.toRows)
private def box21110_3_gram10_run32 : Option (Grid 12) := box21110_3_gram10_run32Rows.map Grid.ofRows
private theorem box21110_3_gram10_run32_eq : (box21110_3_gram10_run0.bind (run row21110Orientation.signs 32 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640)) = box21110_3_gram10_run32 := by decide +kernel

private def box21110_3_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram10_run32.bind (run row21110Orientation.signs 5 0x86baa6b88697a8b6a854))).map Grid.toRows)
private def box21110_3_gram10_run64 : Option (Grid 12) := box21110_3_gram10_run64Rows.map Grid.ofRows
private theorem box21110_3_gram10_run64_eq : (box21110_3_gram10_run32.bind (run row21110Orientation.signs 5 0x86baa6b88697a8b6a854)) = box21110_3_gram10_run64 := by decide +kernel

private theorem box21110_3_gram10_run : box21110_3_gram8_right.bind (run row21110Orientation.signs 69 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640634061409076a495a154605296429532904196409540541091549054957392738453654385327532803282715431423176217321532150219240712042103210) = box21110_3_gram10_run64 :=
  run_from_eq row21110Orientation.signs 32 37 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640634061409076a495a154605296429532904196409540541091549054957392738453654385327532803282715431423176217321532150219240712042103210 box21110_3_gram10_run0_eq (run_from_eq row21110Orientation.signs 32 5 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640 box21110_3_gram10_run32_eq (box21110_3_gram10_run64_eq))

def box21110_3_gram10 : Tree 12 := .close 69 0x86baa6b88697a8b6a8548453867198417621a6907690a4909640864091406140907685a4a854a054607276217690a490964061409076a0546052a49096409076a0546543a05176219640634061409076a495a154605296429532904196409540541091549054957392738453654385327532803282715431423176217321532150219240712042103210
private theorem box21110_3_gram10_checked : box21110_3_gram10.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box21110_3_gram10_run (by decide +kernel)

def box21110_3_gram8 : Tree 12 := .split 14 0x63406052654363406140605265436340605265436340605265436340 1 2 (63275064949247) box21110_3_gram9 box21110_3_gram10
private theorem box21110_3_gram8_checked : box21110_3_gram8.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram8_run box21110_3_gram8_left_eq box21110_3_gram8_right_eq box21110_3_gram9_checked box21110_3_gram10_checked

def box21110_3_gram6 : Tree 12 := .split 13 0x6052532121536543532154103210215353215021321021535321 0 7 (145356154326501) box21110_3_gram7 box21110_3_gram8
private theorem box21110_3_gram6_checked : box21110_3_gram6.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box21110_3_gram6_run box21110_3_gram6_left_eq box21110_3_gram6_right_eq box21110_3_gram7_checked box21110_3_gram8_checked

private def box21110_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram5_right.bind (run row21110Orientation.signs 14 0x82319041913221305410321092737321502121307120321021303210))).map Grid.toRows)
private def box21110_3_gram11_run0 : Option (Grid 12) := box21110_3_gram11_run0Rows.map Grid.ofRows
private theorem box21110_3_gram11_run0_eq : (box21110_3_gram5_right.bind (run row21110Orientation.signs 14 0x82319041913221305410321092737321502121307120321021303210)) = box21110_3_gram11_run0 := by decide +kernel

private theorem box21110_3_gram11_run : box21110_3_gram5_right.bind (run row21110Orientation.signs 14 0x82319041913221305410321092737321502121307120321021303210) = box21110_3_gram11_run0 :=
  box21110_3_gram11_run0_eq

private def box21110_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram11_run0 0 0 0 7 (145356154326501) false).map Grid.toRows)
private def box21110_3_gram11_left : Option (Grid 12) := box21110_3_gram11_leftRows.map Grid.ofRows
private theorem box21110_3_gram11_left_eq : splitChild? row21110Orientation.signs box21110_3_gram11_run0 0 0 0 7 (145356154326501) false = box21110_3_gram11_left := by decide +kernel

private def box21110_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram11_run0 0 0 0 7 (145356154326501) true).map Grid.toRows)
private def box21110_3_gram11_right : Option (Grid 12) := box21110_3_gram11_rightRows.map Grid.ofRows
private theorem box21110_3_gram11_right_eq : splitChild? row21110Orientation.signs box21110_3_gram11_run0 0 0 0 7 (145356154326501) true = box21110_3_gram11_right := by decide +kernel

private def box21110_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram11_left.bind (run row21110Orientation.signs 7 0x9073904393709073907273217120))).map Grid.toRows)
private def box21110_3_gram12_run0 : Option (Grid 12) := box21110_3_gram12_run0Rows.map Grid.ofRows
private theorem box21110_3_gram12_run0_eq : (box21110_3_gram11_left.bind (run row21110Orientation.signs 7 0x9073904393709073907273217120)) = box21110_3_gram12_run0 := by decide +kernel

private theorem box21110_3_gram12_run : box21110_3_gram11_left.bind (run row21110Orientation.signs 7 0x9073904393709073907273217120) = box21110_3_gram12_run0 :=
  box21110_3_gram12_run0_eq

def box21110_3_gram12 : Tree 12 := .close 7 0x9073904393709073907273217120
private theorem box21110_3_gram12_checked : box21110_3_gram12.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram12_run (by decide +kernel)

private def box21110_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram11_right.bind (run row21110Orientation.signs 6 0x927365438132827173217120))).map Grid.toRows)
private def box21110_3_gram13_run0 : Option (Grid 12) := box21110_3_gram13_run0Rows.map Grid.ofRows
private theorem box21110_3_gram13_run0_eq : (box21110_3_gram11_right.bind (run row21110Orientation.signs 6 0x927365438132827173217120)) = box21110_3_gram13_run0 := by decide +kernel

private theorem box21110_3_gram13_run : box21110_3_gram11_right.bind (run row21110Orientation.signs 6 0x927365438132827173217120) = box21110_3_gram13_run0 :=
  box21110_3_gram13_run0_eq

private def box21110_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram13_run0 0 0 1 2 (89190110846503) false).map Grid.toRows)
private def box21110_3_gram13_left : Option (Grid 12) := box21110_3_gram13_leftRows.map Grid.ofRows
private theorem box21110_3_gram13_left_eq : splitChild? row21110Orientation.signs box21110_3_gram13_run0 0 0 1 2 (89190110846503) false = box21110_3_gram13_left := by decide +kernel

private def box21110_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_3_gram13_run0 0 0 1 2 (89190110846503) true).map Grid.toRows)
private def box21110_3_gram13_right : Option (Grid 12) := box21110_3_gram13_rightRows.map Grid.ofRows
private theorem box21110_3_gram13_right_eq : splitChild? row21110Orientation.signs box21110_3_gram13_run0 0 0 1 2 (89190110846503) true = box21110_3_gram13_right := by decide +kernel

private def box21110_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram13_left.bind (run row21110Orientation.signs 32 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453605290428532813280328271a0515410a495a1549573927365436352654293429532753281328271543182314231762165217321532150219240712042103210))).map Grid.toRows)
private def box21110_3_gram14_run0 : Option (Grid 12) := box21110_3_gram14_run0Rows.map Grid.ofRows
private theorem box21110_3_gram14_run0_eq : (box21110_3_gram13_left.bind (run row21110Orientation.signs 32 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453605290428532813280328271a0515410a495a1549573927365436352654293429532753281328271543182314231762165217321532150219240712042103210)) = box21110_3_gram14_run0 := by decide +kernel

private def box21110_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram14_run0.bind (run row21110Orientation.signs 27 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453))).map Grid.toRows)
private def box21110_3_gram14_run32 : Option (Grid 12) := box21110_3_gram14_run32Rows.map Grid.ofRows
private theorem box21110_3_gram14_run32_eq : (box21110_3_gram14_run0.bind (run row21110Orientation.signs 27 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453)) = box21110_3_gram14_run32 := by decide +kernel

private theorem box21110_3_gram14_run : box21110_3_gram13_left.bind (run row21110Orientation.signs 59 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453605290428532813280328271a0515410a495a1549573927365436352654293429532753281328271543182314231762165217321532150219240712042103210) = box21110_3_gram14_run32 :=
  run_from_eq row21110Orientation.signs 32 27 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453605290428532813280328271a0515410a495a1549573927365436352654293429532753281328271543182314231762165217321532150219240712042103210 box21110_3_gram14_run0_eq (box21110_3_gram14_run32_eq)

def box21110_3_gram14 : Tree 12 := .close 59 0xb486b4a5b58485328261a490a46084608640614086baa6b8a8b6b486a854a05460728671a6907690a4909640864085406140a0548453605290428532813280328271a0515410a495a1549573927365436352654293429532753281328271543182314231762165217321532150219240712042103210
private theorem box21110_3_gram14_checked : box21110_3_gram14.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box21110_3_gram14_run (by decide +kernel)

private def box21110_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram13_right.bind (run row21110Orientation.signs 32 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a495957392738073605265429342953275328432813271328271543182314231732153215021213071203210))).map Grid.toRows)
private def box21110_3_gram15_run0 : Option (Grid 12) := box21110_3_gram15_run0Rows.map Grid.ofRows
private theorem box21110_3_gram15_run0_eq : (box21110_3_gram13_right.bind (run row21110Orientation.signs 32 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a495957392738073605265429342953275328432813271328271543182314231732153215021213071203210)) = box21110_3_gram15_run0 := by decide +kernel

private def box21110_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_3_gram15_run0.bind (run row21110Orientation.signs 8 0x54a9a4b8b486a8548453953285328671))).map Grid.toRows)
private def box21110_3_gram15_run32 : Option (Grid 12) := box21110_3_gram15_run32Rows.map Grid.ofRows
private theorem box21110_3_gram15_run32_eq : (box21110_3_gram15_run0.bind (run row21110Orientation.signs 8 0x54a9a4b8b486a8548453953285328671)) = box21110_3_gram15_run32 := by decide +kernel

private theorem box21110_3_gram15_run : box21110_3_gram13_right.bind (run row21110Orientation.signs 40 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a495957392738073605265429342953275328432813271328271543182314231732153215021213071203210) = box21110_3_gram15_run32 :=
  run_from_eq row21110Orientation.signs 32 8 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a495957392738073605265429342953275328432813271328271543182314231732153215021213071203210 box21110_3_gram15_run0_eq (box21110_3_gram15_run32_eq)

def box21110_3_gram15 : Tree 12 := .close 40 0x54a9a4b8b486a85484539532853286718271762153218640854061402130712054103210a495957392738073605265429342953275328432813271328271543182314231732153215021213071203210
private theorem box21110_3_gram15_checked : box21110_3_gram15.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box21110_3_gram15_run (by decide +kernel)

def box21110_3_gram13 : Tree 12 := .split 6 0x927365438132827173217120 1 2 (89190110846503) box21110_3_gram14 box21110_3_gram15
private theorem box21110_3_gram13_checked : box21110_3_gram13.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram13_run box21110_3_gram13_left_eq box21110_3_gram13_right_eq box21110_3_gram14_checked box21110_3_gram15_checked

def box21110_3_gram11 : Tree 12 := .split 14 0x82319041913221305410321092737321502121307120321021303210 0 7 (145356154326501) box21110_3_gram12 box21110_3_gram13
private theorem box21110_3_gram11_checked : box21110_3_gram11.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box21110_3_gram11_run box21110_3_gram11_left_eq box21110_3_gram11_right_eq box21110_3_gram12_checked box21110_3_gram13_checked

def box21110_3_gram5 : Tree 12 := .split 0 0x0 1 2 (78904284305223) box21110_3_gram6 box21110_3_gram11
theorem box21110_3_gram5_checked : box21110_3_gram5.checkToFrom row21110Orientation.signs (fun _ => false) box21110_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box21110_3_gram5_run box21110_3_gram5_left_eq box21110_3_gram5_right_eq box21110_3_gram6_checked box21110_3_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
