module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box02.Bounds

/-! # Gram checks for row 21891 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21891_2_gram12_run : box21891_2_gram0_right.bind (run row21891Orientation.signs 0 0x0) = box21891_2_gram0_right :=
  run_from_zero row21891Orientation.signs 0 box21891_2_gram0_right

private def box21891_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram0_right 0 0 2 4 (-60416858610375) false).map Grid.toRows)
private def box21891_2_gram12_left : Option (Grid 12) := box21891_2_gram12_leftRows.map Grid.ofRows
private theorem box21891_2_gram12_left_eq : splitChild? row21891Orientation.signs box21891_2_gram0_right 0 0 2 4 (-60416858610375) false = box21891_2_gram12_left := by decide +kernel

private def box21891_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram0_right 0 0 2 4 (-60416858610375) true).map Grid.toRows)
private def box21891_2_gram12_right : Option (Grid 12) := box21891_2_gram12_rightRows.map Grid.ofRows
private theorem box21891_2_gram12_right_eq : splitChild? row21891Orientation.signs box21891_2_gram0_right 0 0 2 4 (-60416858610375) true = box21891_2_gram12_right := by decide +kernel

private theorem box21891_2_gram13_run : box21891_2_gram12_left.bind (run row21891Orientation.signs 0 0x0) = box21891_2_gram12_left :=
  run_from_zero row21891Orientation.signs 0 box21891_2_gram12_left

private def box21891_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram12_left 0 0 1 2 (78145238784534) false).map Grid.toRows)
private def box21891_2_gram13_left : Option (Grid 12) := box21891_2_gram13_leftRows.map Grid.ofRows
private theorem box21891_2_gram13_left_eq : splitChild? row21891Orientation.signs box21891_2_gram12_left 0 0 1 2 (78145238784534) false = box21891_2_gram13_left := by decide +kernel

private def box21891_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram12_left 0 0 1 2 (78145238784534) true).map Grid.toRows)
private def box21891_2_gram13_right : Option (Grid 12) := box21891_2_gram13_rightRows.map Grid.ofRows
private theorem box21891_2_gram13_right_eq : splitChild? row21891Orientation.signs box21891_2_gram12_left 0 0 1 2 (78145238784534) true = box21891_2_gram13_right := by decide +kernel

private def box21891_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram13_left.bind (run row21891Orientation.signs 18 0x5431432132102153a1425321321021534381705184215321321021538271325153215021))).map Grid.toRows)
private def box21891_2_gram14_run0 : Option (Grid 12) := box21891_2_gram14_run0Rows.map Grid.ofRows
private theorem box21891_2_gram14_run0_eq : (box21891_2_gram13_left.bind (run row21891Orientation.signs 18 0x5431432132102153a1425321321021534381705184215321321021538271325153215021)) = box21891_2_gram14_run0 := by decide +kernel

private theorem box21891_2_gram14_run : box21891_2_gram13_left.bind (run row21891Orientation.signs 18 0x5431432132102153a1425321321021534381705184215321321021538271325153215021) = box21891_2_gram14_run0 :=
  box21891_2_gram14_run0_eq

private def box21891_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram14_run0 0 0 2 4 (-82748522953620) false).map Grid.toRows)
private def box21891_2_gram14_left : Option (Grid 12) := box21891_2_gram14_leftRows.map Grid.ofRows
private theorem box21891_2_gram14_left_eq : splitChild? row21891Orientation.signs box21891_2_gram14_run0 0 0 2 4 (-82748522953620) false = box21891_2_gram14_left := by decide +kernel

private def box21891_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram14_run0 0 0 2 4 (-82748522953620) true).map Grid.toRows)
private def box21891_2_gram14_right : Option (Grid 12) := box21891_2_gram14_rightRows.map Grid.ofRows
private theorem box21891_2_gram14_right_eq : splitChild? row21891Orientation.signs box21891_2_gram14_run0 0 0 2 4 (-82748522953620) true = box21891_2_gram14_right := by decide +kernel

private def box21891_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram14_left.bind (run row21891Orientation.signs 27 0x716461729460716461724051716461725432435171646172543243517164614254324351a051617260727642a0427042543243515421))).map Grid.toRows)
private def box21891_2_gram15_run0 : Option (Grid 12) := box21891_2_gram15_run0Rows.map Grid.ofRows
private theorem box21891_2_gram15_run0_eq : (box21891_2_gram14_left.bind (run row21891Orientation.signs 27 0x716461729460716461724051716461725432435171646172543243517164614254324351a051617260727642a0427042543243515421)) = box21891_2_gram15_run0 := by decide +kernel

private theorem box21891_2_gram15_run : box21891_2_gram14_left.bind (run row21891Orientation.signs 27 0x716461729460716461724051716461725432435171646172543243517164614254324351a051617260727642a0427042543243515421) = box21891_2_gram15_run0 :=
  box21891_2_gram15_run0_eq

private def box21891_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram15_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21891_2_gram15_left : Option (Grid 12) := box21891_2_gram15_leftRows.map Grid.ofRows
private theorem box21891_2_gram15_left_eq : splitChild? row21891Orientation.signs box21891_2_gram15_run0 0 0 1 2 (62454279551934) false = box21891_2_gram15_left := by decide +kernel

private def box21891_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram15_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21891_2_gram15_right : Option (Grid 12) := box21891_2_gram15_rightRows.map Grid.ofRows
private theorem box21891_2_gram15_right_eq : splitChild? row21891Orientation.signs box21891_2_gram15_run0 0 0 1 2 (62454279551934) true = box21891_2_gram15_right := by decide +kernel

private def box21891_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram15_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a8609460a9402130321086747164a0542153904361726142853284325432813282714351325140515431542153214321))).map Grid.toRows)
private def box21891_2_gram16_run0 : Option (Grid 12) := box21891_2_gram16_run0Rows.map Grid.ofRows
private theorem box21891_2_gram16_run0_eq : (box21891_2_gram15_left.bind (run row21891Orientation.signs 32 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a8609460a9402130321086747164a0542153904361726142853284325432813282714351325140515431542153214321)) = box21891_2_gram16_run0 := by decide +kernel

private def box21891_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram16_run0.bind (run row21891Orientation.signs 6 0xa8b9a9b8a854985395438532))).map Grid.toRows)
private def box21891_2_gram16_run32 : Option (Grid 12) := box21891_2_gram16_run32Rows.map Grid.ofRows
private theorem box21891_2_gram16_run32_eq : (box21891_2_gram16_run0.bind (run row21891Orientation.signs 6 0xa8b9a9b8a854985395438532)) = box21891_2_gram16_run32 := by decide +kernel

private theorem box21891_2_gram16_run : box21891_2_gram15_left.bind (run row21891Orientation.signs 38 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a8609460a9402130321086747164a0542153904361726142853284325432813282714351325140515431542153214321) = box21891_2_gram16_run32 :=
  run_from_eq row21891Orientation.signs 32 6 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a8609460a9402130321086747164a0542153904361726142853284325432813282714351325140515431542153214321 box21891_2_gram16_run0_eq (box21891_2_gram16_run32_eq)

def box21891_2_gram16 : Tree 12 := .close 38 0xa8b9a9b8a85498539543853284328271a85143515431542153214321a8609460a9402130321086747164a0542153904361726142853284325432813282714351325140515431542153214321
private theorem box21891_2_gram16_checked : box21891_2_gram16.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram16_run (by decide +kernel)

private def box21891_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram15_right.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a97164928361729762813298718271a940a2409240716491436172976281328271a051a82173219460a24092407164a35492436172a342a142614282714051a34154215321432150213210))).map Grid.toRows)
private def box21891_2_gram17_run0 : Option (Grid 12) := box21891_2_gram17_run0Rows.map Grid.ofRows
private theorem box21891_2_gram17_run0_eq : (box21891_2_gram15_right.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a97164928361729762813298718271a940a2409240716491436172976281328271a051a82173219460a24092407164a35492436172a342a142614282714051a34154215321432150213210)) = box21891_2_gram17_run0 := by decide +kernel

private def box21891_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram17_run0.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a971649283617297628132))).map Grid.toRows)
private def box21891_2_gram17_run32 : Option (Grid 12) := box21891_2_gram17_run32Rows.map Grid.ofRows
private theorem box21891_2_gram17_run32_eq : (box21891_2_gram17_run0.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a971649283617297628132)) = box21891_2_gram17_run32 := by decide +kernel

private def box21891_2_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram17_run32.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b6))).map Grid.toRows)
private def box21891_2_gram17_run64 : Option (Grid 12) := box21891_2_gram17_run64Rows.map Grid.ofRows
private theorem box21891_2_gram17_run64_eq : (box21891_2_gram17_run32.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b6)) = box21891_2_gram17_run64 := by decide +kernel

private def box21891_2_gram17_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram17_run64.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8))).map Grid.toRows)
private def box21891_2_gram17_run96 : Option (Grid 12) := box21891_2_gram17_run96Rows.map Grid.ofRows
private theorem box21891_2_gram17_run96_eq : (box21891_2_gram17_run64.bind (run row21891Orientation.signs 32 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8)) = box21891_2_gram17_run96 := by decide +kernel

private def box21891_2_gram17_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram17_run96.bind (run row21891Orientation.signs 15 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a382976285329781))).map Grid.toRows)
private def box21891_2_gram17_run128 : Option (Grid 12) := box21891_2_gram17_run128Rows.map Grid.ofRows
private theorem box21891_2_gram17_run128_eq : (box21891_2_gram17_run96.bind (run row21891Orientation.signs 15 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a382976285329781)) = box21891_2_gram17_run128 := by decide +kernel

private theorem box21891_2_gram17_run : box21891_2_gram15_right.bind (run row21891Orientation.signs 143 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a97164928361729762813298718271a940a2409240716491436172976281328271a051a82173219460a24092407164a35492436172a342a142614282714051a34154215321432150213210) = box21891_2_gram17_run128 :=
  run_from_eq row21891Orientation.signs 32 111 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a97164928361729762813298718271a940a2409240716491436172976281328271a051a82173219460a24092407164a35492436172a342a142614282714051a34154215321432150213210 box21891_2_gram17_run0_eq (run_from_eq row21891Orientation.signs 32 79 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a971649283617297628132 box21891_2_gram17_run32_eq (run_from_eq row21891Orientation.signs 32 47 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b6 box21891_2_gram17_run64_eq (run_from_eq row21891Orientation.signs 32 15 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8 box21891_2_gram17_run96_eq (box21891_2_gram17_run128_eq))))

def box21891_2_gram17 : Tree 12 := .close 143 0x83b9b3a9a9b8b39898a5a974a35454a39583a7539543a3829762853297818271a8519460924098baa8b9a9b8928390838132803298718271a85180219460a94098baa8b9a9b890839762853281328032978198718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8928397628532813298718271a85198baa8b9a9b8716492836172976285327532813298718271a851a8b9a9b671649283617297628532813298718271b6a9a9b67164928361729762813298718271b6a9a9b67164928361729762813298718271b6a97164928361729762813298718271a940a2409240716491436172976281328271a051a82173219460a24092407164a35492436172a342a142614282714051a34154215321432150213210
private theorem box21891_2_gram17_checked : box21891_2_gram17.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram17_run (by decide +kernel)

def box21891_2_gram15 : Tree 12 := .split 27 0x716461729460716461724051716461725432435171646172543243517164614254324351a051617260727642a0427042543243515421 1 2 (62454279551934) box21891_2_gram16 box21891_2_gram17
private theorem box21891_2_gram15_checked : box21891_2_gram15.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box21891_2_gram15_run box21891_2_gram15_left_eq box21891_2_gram15_right_eq box21891_2_gram16_checked box21891_2_gram17_checked

private def box21891_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram14_right.bind (run row21891Orientation.signs 13 0x9460904343514051946061726072764270425432405154214321))).map Grid.toRows)
private def box21891_2_gram18_run0 : Option (Grid 12) := box21891_2_gram18_run0Rows.map Grid.ofRows
private theorem box21891_2_gram18_run0_eq : (box21891_2_gram14_right.bind (run row21891Orientation.signs 13 0x9460904343514051946061726072764270425432405154214321)) = box21891_2_gram18_run0 := by decide +kernel

private theorem box21891_2_gram18_run : box21891_2_gram14_right.bind (run row21891Orientation.signs 13 0x9460904343514051946061726072764270425432405154214321) = box21891_2_gram18_run0 :=
  box21891_2_gram18_run0_eq

private def box21891_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram18_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21891_2_gram18_left : Option (Grid 12) := box21891_2_gram18_leftRows.map Grid.ofRows
private theorem box21891_2_gram18_left_eq : splitChild? row21891Orientation.signs box21891_2_gram18_run0 0 0 1 2 (62454279551934) false = box21891_2_gram18_left := by decide +kernel

private def box21891_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram18_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21891_2_gram18_right : Option (Grid 12) := box21891_2_gram18_rightRows.map Grid.ofRows
private theorem box21891_2_gram18_right_eq : splitChild? row21891Orientation.signs box21891_2_gram18_run0 0 0 1 2 (62454279551934) true = box21891_2_gram18_right := by decide +kernel

private def box21891_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram18_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a86586748493985395438532843282714351654154315421532143219460a940a640213032107164a05421539043614254328132827143513251a051405154315421532143215021))).map Grid.toRows)
private def box21891_2_gram19_run0 : Option (Grid 12) := box21891_2_gram19_run0Rows.map Grid.ofRows
private theorem box21891_2_gram19_run0_eq : (box21891_2_gram18_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a86586748493985395438532843282714351654154315421532143219460a940a640213032107164a05421539043614254328132827143513251a051405154315421532143215021)) = box21891_2_gram19_run0 := by decide +kernel

private def box21891_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram19_run0.bind (run row21891Orientation.signs 7 0x98baa8b9a9b8a865867484939853))).map Grid.toRows)
private def box21891_2_gram19_run32 : Option (Grid 12) := box21891_2_gram19_run32Rows.map Grid.ofRows
private theorem box21891_2_gram19_run32_eq : (box21891_2_gram19_run0.bind (run row21891Orientation.signs 7 0x98baa8b9a9b8a865867484939853)) = box21891_2_gram19_run32 := by decide +kernel

private theorem box21891_2_gram19_run : box21891_2_gram18_left.bind (run row21891Orientation.signs 39 0x98baa8b9a9b8a86586748493985395438532843282714351654154315421532143219460a940a640213032107164a05421539043614254328132827143513251a051405154315421532143215021) = box21891_2_gram19_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0x98baa8b9a9b8a86586748493985395438532843282714351654154315421532143219460a940a640213032107164a05421539043614254328132827143513251a051405154315421532143215021 box21891_2_gram19_run0_eq (box21891_2_gram19_run32_eq)

def box21891_2_gram19 : Tree 12 := .close 39 0x98baa8b9a9b8a86586748493985395438532843282714351654154315421532143219460a940a640213032107164a05421539043614254328132827143513251a051405154315421532143215021
private theorem box21891_2_gram19_checked : box21891_2_gram19.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram19_run (by decide +kernel)

private def box21891_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram18_right.bind (run row21891Orientation.signs 16 0x9460a940a0549043a05194607164a15490436142405154215321432150213210))).map Grid.toRows)
private def box21891_2_gram20_run0 : Option (Grid 12) := box21891_2_gram20_run0Rows.map Grid.ofRows
private theorem box21891_2_gram20_run0_eq : (box21891_2_gram18_right.bind (run row21891Orientation.signs 16 0x9460a940a0549043a05194607164a15490436142405154215321432150213210)) = box21891_2_gram20_run0 := by decide +kernel

private theorem box21891_2_gram20_run : box21891_2_gram18_right.bind (run row21891Orientation.signs 16 0x9460a940a0549043a05194607164a15490436142405154215321432150213210) = box21891_2_gram20_run0 :=
  box21891_2_gram20_run0_eq

private def box21891_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram20_run0 0 0 2 4 (-71582690781998) false).map Grid.toRows)
private def box21891_2_gram20_left : Option (Grid 12) := box21891_2_gram20_leftRows.map Grid.ofRows
private theorem box21891_2_gram20_left_eq : splitChild? row21891Orientation.signs box21891_2_gram20_run0 0 0 2 4 (-71582690781998) false = box21891_2_gram20_left := by decide +kernel

private def box21891_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram20_run0 0 0 2 4 (-71582690781998) true).map Grid.toRows)
private def box21891_2_gram20_right : Option (Grid 12) := box21891_2_gram20_rightRows.map Grid.ofRows
private theorem box21891_2_gram20_right_eq : splitChild? row21891Orientation.signs box21891_2_gram20_run0 0 0 2 4 (-71582690781998) true = box21891_2_gram20_right := by decide +kernel

private def box21891_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram20_left.bind (run row21891Orientation.signs 32 0x9762978192818271924098baa8b9a9b8a854914385328432813298718271a8219460a940a2407164a154a054914390436072976276426142a042704282714051542143219240))).map Grid.toRows)
private def box21891_2_gram21_run0 : Option (Grid 12) := box21891_2_gram21_run0Rows.map Grid.ofRows
private theorem box21891_2_gram21_run0_eq : (box21891_2_gram20_left.bind (run row21891Orientation.signs 32 0x9762978192818271924098baa8b9a9b8a854914385328432813298718271a8219460a940a2407164a154a054914390436072976276426142a042704282714051542143219240)) = box21891_2_gram21_run0 := by decide +kernel

private def box21891_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram21_run0.bind (run row21891Orientation.signs 3 0x976297819281))).map Grid.toRows)
private def box21891_2_gram21_run32 : Option (Grid 12) := box21891_2_gram21_run32Rows.map Grid.ofRows
private theorem box21891_2_gram21_run32_eq : (box21891_2_gram21_run0.bind (run row21891Orientation.signs 3 0x976297819281)) = box21891_2_gram21_run32 := by decide +kernel

private theorem box21891_2_gram21_run : box21891_2_gram20_left.bind (run row21891Orientation.signs 35 0x9762978192818271924098baa8b9a9b8a854914385328432813298718271a8219460a940a2407164a154a054914390436072976276426142a042704282714051542143219240) = box21891_2_gram21_run32 :=
  run_from_eq row21891Orientation.signs 32 3 0x9762978192818271924098baa8b9a9b8a854914385328432813298718271a8219460a940a2407164a154a054914390436072976276426142a042704282714051542143219240 box21891_2_gram21_run0_eq (box21891_2_gram21_run32_eq)

def box21891_2_gram21 : Tree 12 := .close 35 0x9762978192818271924098baa8b9a9b8a854914385328432813298718271a8219460a940a2407164a154a054914390436072976276426142a042704282714051542143219240
private theorem box21891_2_gram21_checked : box21891_2_gram21.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram21_run (by decide +kernel)

private def box21891_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram20_right.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b8a86586748493914397628532843281329871827165419460a940924098baa865a06586747164a0549143904360729762764261427042853284325432827140516541542143219240))).map Grid.toRows)
private def box21891_2_gram22_run0 : Option (Grid 12) := box21891_2_gram22_run0Rows.map Grid.ofRows
private theorem box21891_2_gram22_run0_eq : (box21891_2_gram20_right.bind (run row21891Orientation.signs 32 0x987198baa8b9a9b8a86586748493914397628532843281329871827165419460a940924098baa865a06586747164a0549143904360729762764261427042853284325432827140516541542143219240)) = box21891_2_gram22_run0 := by decide +kernel

private def box21891_2_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram22_run0.bind (run row21891Orientation.signs 8 0x987198baa8b9a9b8a865867484939143))).map Grid.toRows)
private def box21891_2_gram22_run32 : Option (Grid 12) := box21891_2_gram22_run32Rows.map Grid.ofRows
private theorem box21891_2_gram22_run32_eq : (box21891_2_gram22_run0.bind (run row21891Orientation.signs 8 0x987198baa8b9a9b8a865867484939143)) = box21891_2_gram22_run32 := by decide +kernel

private theorem box21891_2_gram22_run : box21891_2_gram20_right.bind (run row21891Orientation.signs 40 0x987198baa8b9a9b8a86586748493914397628532843281329871827165419460a940924098baa865a06586747164a0549143904360729762764261427042853284325432827140516541542143219240) = box21891_2_gram22_run32 :=
  run_from_eq row21891Orientation.signs 32 8 0x987198baa8b9a9b8a86586748493914397628532843281329871827165419460a940924098baa865a06586747164a0549143904360729762764261427042853284325432827140516541542143219240 box21891_2_gram22_run0_eq (box21891_2_gram22_run32_eq)

def box21891_2_gram22 : Tree 12 := .close 40 0x987198baa8b9a9b8a86586748493914397628532843281329871827165419460a940924098baa865a06586747164a0549143904360729762764261427042853284325432827140516541542143219240
private theorem box21891_2_gram22_checked : box21891_2_gram22.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram22_run (by decide +kernel)

def box21891_2_gram20 : Tree 12 := .split 16 0x9460a940a0549043a05194607164a15490436142405154215321432150213210 2 4 (-71582690781998) box21891_2_gram21 box21891_2_gram22
private theorem box21891_2_gram20_checked : box21891_2_gram20.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram20_run box21891_2_gram20_left_eq box21891_2_gram20_right_eq box21891_2_gram21_checked box21891_2_gram22_checked

def box21891_2_gram18 : Tree 12 := .split 13 0x9460904343514051946061726072764270425432405154214321 1 2 (62454279551934) box21891_2_gram19 box21891_2_gram20
private theorem box21891_2_gram18_checked : box21891_2_gram18.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram18_run box21891_2_gram18_left_eq box21891_2_gram18_right_eq box21891_2_gram19_checked box21891_2_gram20_checked

def box21891_2_gram14 : Tree 12 := .split 18 0x5431432132102153a1425321321021534381705184215321321021538271325153215021 2 4 (-82748522953620) box21891_2_gram15 box21891_2_gram18
private theorem box21891_2_gram14_checked : box21891_2_gram14.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box21891_2_gram14_run box21891_2_gram14_left_eq box21891_2_gram14_right_eq box21891_2_gram15_checked box21891_2_gram18_checked

private def box21891_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram13_right.bind (run row21891Orientation.signs 32 0x81328271732132107532813270328271a0518231732150212130321081322130321082312130321021303210437221303210a341432121303210a142827121303210))).map Grid.toRows)
private def box21891_2_gram23_run0 : Option (Grid 12) := box21891_2_gram23_run0Rows.map Grid.ofRows
private theorem box21891_2_gram23_run0_eq : (box21891_2_gram13_right.bind (run row21891Orientation.signs 32 0x81328271732132107532813270328271a0518231732150212130321081322130321082312130321021303210437221303210a341432121303210a142827121303210)) = box21891_2_gram23_run0 := by decide +kernel

private def box21891_2_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram23_run0.bind (run row21891Orientation.signs 1 0x8132))).map Grid.toRows)
private def box21891_2_gram23_run32 : Option (Grid 12) := box21891_2_gram23_run32Rows.map Grid.ofRows
private theorem box21891_2_gram23_run32_eq : (box21891_2_gram23_run0.bind (run row21891Orientation.signs 1 0x8132)) = box21891_2_gram23_run32 := by decide +kernel

private theorem box21891_2_gram23_run : box21891_2_gram13_right.bind (run row21891Orientation.signs 33 0x81328271732132107532813270328271a0518231732150212130321081322130321082312130321021303210437221303210a341432121303210a142827121303210) = box21891_2_gram23_run32 :=
  run_from_eq row21891Orientation.signs 32 1 0x81328271732132107532813270328271a0518231732150212130321081322130321082312130321021303210437221303210a341432121303210a142827121303210 box21891_2_gram23_run0_eq (box21891_2_gram23_run32_eq)

private def box21891_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram23_run32 0 0 2 4 (-82748522953620) false).map Grid.toRows)
private def box21891_2_gram23_left : Option (Grid 12) := box21891_2_gram23_leftRows.map Grid.ofRows
private theorem box21891_2_gram23_left_eq : splitChild? row21891Orientation.signs box21891_2_gram23_run32 0 0 2 4 (-82748522953620) false = box21891_2_gram23_left := by decide +kernel

private def box21891_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram23_run32 0 0 2 4 (-82748522953620) true).map Grid.toRows)
private def box21891_2_gram23_right : Option (Grid 12) := box21891_2_gram23_rightRows.map Grid.ofRows
private theorem box21891_2_gram23_right_eq : splitChild? row21891Orientation.signs box21891_2_gram23_run32 0 0 2 4 (-82748522953620) true = box21891_2_gram23_right := by decide +kernel

private def box21891_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram23_left.bind (run row21891Orientation.signs 6 0xa051946060727642a142a240))).map Grid.toRows)
private def box21891_2_gram24_run0 : Option (Grid 12) := box21891_2_gram24_run0Rows.map Grid.ofRows
private theorem box21891_2_gram24_run0_eq : (box21891_2_gram23_left.bind (run row21891Orientation.signs 6 0xa051946060727642a142a240)) = box21891_2_gram24_run0 := by decide +kernel

private theorem box21891_2_gram24_run : box21891_2_gram23_left.bind (run row21891Orientation.signs 6 0xa051946060727642a142a240) = box21891_2_gram24_run0 :=
  box21891_2_gram24_run0_eq

private def box21891_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram24_run0 0 0 2 4 (-93914355125242) false).map Grid.toRows)
private def box21891_2_gram24_left : Option (Grid 12) := box21891_2_gram24_leftRows.map Grid.ofRows
private theorem box21891_2_gram24_left_eq : splitChild? row21891Orientation.signs box21891_2_gram24_run0 0 0 2 4 (-93914355125242) false = box21891_2_gram24_left := by decide +kernel

private def box21891_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram24_run0 0 0 2 4 (-93914355125242) true).map Grid.toRows)
private def box21891_2_gram24_right : Option (Grid 12) := box21891_2_gram24_rightRows.map Grid.ofRows
private theorem box21891_2_gram24_right_eq : splitChild? row21891Orientation.signs box21891_2_gram24_run0 0 0 2 4 (-93914355125242) true = box21891_2_gram24_right := by decide +kernel

private def box21891_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram24_left.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8a674a76298718671a860a94098baa8b9a67471648693a253a762a73297819871a051a821a3216190a960976094609160a64097649163a2536372617260727642a342a142a04270424031a3214321))).map Grid.toRows)
private def box21891_2_gram25_run0 : Option (Grid 12) := box21891_2_gram25_run0Rows.map Grid.ofRows
private theorem box21891_2_gram25_run0_eq : (box21891_2_gram24_left.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8a674a76298718671a860a94098baa8b9a67471648693a253a762a73297819871a051a821a3216190a960976094609160a64097649163a2536372617260727642a342a142a04270424031a3214321)) = box21891_2_gram25_run0 := by decide +kernel

private def box21891_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram25_run0.bind (run row21891Orientation.signs 10 0x86bab6a9a9b8a674a76298718671a860a94098ba))).map Grid.toRows)
private def box21891_2_gram25_run32 : Option (Grid 12) := box21891_2_gram25_run32Rows.map Grid.ofRows
private theorem box21891_2_gram25_run32_eq : (box21891_2_gram25_run0.bind (run row21891Orientation.signs 10 0x86bab6a9a9b8a674a76298718671a860a94098ba)) = box21891_2_gram25_run32 := by decide +kernel

private theorem box21891_2_gram25_run : box21891_2_gram24_left.bind (run row21891Orientation.signs 42 0x86bab6a9a9b8a674a76298718671a860a94098baa8b9a67471648693a253a762a73297819871a051a821a3216190a960976094609160a64097649163a2536372617260727642a342a142a04270424031a3214321) = box21891_2_gram25_run32 :=
  run_from_eq row21891Orientation.signs 32 10 0x86bab6a9a9b8a674a76298718671a860a94098baa8b9a67471648693a253a762a73297819871a051a821a3216190a960976094609160a64097649163a2536372617260727642a342a142a04270424031a3214321 box21891_2_gram25_run0_eq (box21891_2_gram25_run32_eq)

def box21891_2_gram25 : Tree 12 := .close 42 0x86bab6a9a9b8a674a76298718671a860a94098baa8b9a67471648693a253a762a73297819871a051a821a3216190a960976094609160a64097649163a2536372617260727642a342a142a04270424031a3214321
private theorem box21891_2_gram25_checked : box21891_2_gram25.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram25_run (by decide +kernel)

private def box21891_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram24_right.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460a9409240b6a971649163a25397626142704281325371827140515421a96094609260a64092406372617260727642a34273427142a04270425432a34140314321))).map Grid.toRows)
private def box21891_2_gram26_run0 : Option (Grid 12) := box21891_2_gram26_run0Rows.map Grid.ofRows
private theorem box21891_2_gram26_run0_eq : (box21891_2_gram24_right.bind (run row21891Orientation.signs 32 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460a9409240b6a971649163a25397626142704281325371827140515421a96094609260a64092406372617260727642a34273427142a04270425432a34140314321)) = box21891_2_gram26_run0 := by decide +kernel

private def box21891_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram26_run0.bind (run row21891Orientation.signs 31 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460))).map Grid.toRows)
private def box21891_2_gram26_run32 : Option (Grid 12) := box21891_2_gram26_run32Rows.map Grid.ofRows
private theorem box21891_2_gram26_run32_eq : (box21891_2_gram26_run0.bind (run row21891Orientation.signs 31 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460)) = box21891_2_gram26_run32 := by decide +kernel

private theorem box21891_2_gram26_run : box21891_2_gram24_right.bind (run row21891Orientation.signs 63 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460a9409240b6a971649163a25397626142704281325371827140515421a96094609260a64092406372617260727642a34273427142a04270425432a34140314321) = box21891_2_gram26_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460a9409240b6a971649163a25397626142704281325371827140515421a96094609260a64092406372617260727642a34273427142a04270425432a34140314321 box21891_2_gram26_run0_eq (box21891_2_gram26_run32_eq)

def box21891_2_gram26 : Tree 12 := .close 63 0x86a08690a64098baa8b9a9b880a6a0868693908398718671a8218021a94098baa8b9a9b6a6748693a253914397628132987153718271a751a82197609460a9409240b6a971649163a25397626142704281325371827140515421a96094609260a64092406372617260727642a34273427142a04270425432a34140314321
private theorem box21891_2_gram26_checked : box21891_2_gram26.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram24_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram26_run (by decide +kernel)

def box21891_2_gram24 : Tree 12 := .split 6 0xa051946060727642a142a240 2 4 (-93914355125242) box21891_2_gram25 box21891_2_gram26
private theorem box21891_2_gram24_checked : box21891_2_gram24.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram23_left = true :=
  Tree.checkToFrom_split_eq box21891_2_gram24_run box21891_2_gram24_left_eq box21891_2_gram24_right_eq box21891_2_gram25_checked box21891_2_gram26_checked

private def box21891_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram23_right.bind (run row21891Orientation.signs 24 0xb6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a940946040515421617260727642a04270425432a341))).map Grid.toRows)
private def box21891_2_gram27_run0 : Option (Grid 12) := box21891_2_gram27_run0Rows.map Grid.ofRows
private theorem box21891_2_gram27_run0_eq : (box21891_2_gram23_right.bind (run row21891Orientation.signs 24 0xb6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a940946040515421617260727642a04270425432a341)) = box21891_2_gram27_run0 := by decide +kernel

private theorem box21891_2_gram27_run : box21891_2_gram23_right.bind (run row21891Orientation.signs 24 0xb6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a940946040515421617260727642a04270425432a341) = box21891_2_gram27_run0 :=
  box21891_2_gram27_run0_eq

private def box21891_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram27_run0 0 0 2 4 (-71582690781998) false).map Grid.toRows)
private def box21891_2_gram27_left : Option (Grid 12) := box21891_2_gram27_leftRows.map Grid.ofRows
private theorem box21891_2_gram27_left_eq : splitChild? row21891Orientation.signs box21891_2_gram27_run0 0 0 2 4 (-71582690781998) false = box21891_2_gram27_left := by decide +kernel

private def box21891_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram27_run0 0 0 2 4 (-71582690781998) true).map Grid.toRows)
private def box21891_2_gram27_right : Option (Grid 12) := box21891_2_gram27_rightRows.map Grid.ofRows
private theorem box21891_2_gram27_right_eq : splitChild? row21891Orientation.signs box21891_2_gram27_run0 0 0 2 4 (-71582690781998) true = box21891_2_gram27_right := by decide +kernel

private def box21891_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram27_left.bind (run row21891Orientation.signs 32 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b697628132987185718271a851a9409240b6a9a9b691439762813285718271a051a8609460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321))).map Grid.toRows)
private def box21891_2_gram28_run0 : Option (Grid 12) := box21891_2_gram28_run0Rows.map Grid.ofRows
private theorem box21891_2_gram28_run0_eq : (box21891_2_gram27_left.bind (run row21891Orientation.signs 32 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b697628132987185718271a851a9409240b6a9a9b691439762813285718271a051a8609460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321)) = box21891_2_gram28_run0 := by decide +kernel

private def box21891_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram28_run0.bind (run row21891Orientation.signs 32 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b69762813298718571))).map Grid.toRows)
private def box21891_2_gram28_run32 : Option (Grid 12) := box21891_2_gram28_run32Rows.map Grid.ofRows
private theorem box21891_2_gram28_run32_eq : (box21891_2_gram28_run0.bind (run row21891Orientation.signs 32 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b69762813298718571)) = box21891_2_gram28_run32 := by decide +kernel

private def box21891_2_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram28_run32.bind (run row21891Orientation.signs 29 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940))).map Grid.toRows)
private def box21891_2_gram28_run64 : Option (Grid 12) := box21891_2_gram28_run64Rows.map Grid.ofRows
private theorem box21891_2_gram28_run64_eq : (box21891_2_gram28_run32.bind (run row21891Orientation.signs 29 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940)) = box21891_2_gram28_run64 := by decide +kernel

private theorem box21891_2_gram28_run : box21891_2_gram27_left.bind (run row21891Orientation.signs 93 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b697628132987185718271a851a9409240b6a9a9b691439762813285718271a051a8609460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321) = box21891_2_gram28_run64 :=
  run_from_eq row21891Orientation.signs 32 61 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b697628132987185718271a851a9409240b6a9a9b691439762813285718271a051a8609460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321 box21891_2_gram28_run0_eq (run_from_eq row21891Orientation.signs 32 29 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b69762813298718571 box21891_2_gram28_run32_eq (box21891_2_gram28_run64_eq))

def box21891_2_gram28 : Tree 12 := .close 93 0xa382a352a281a251a340a8b9a9b8a186a086869398718671a860a940a64098baa8b9a9b8a0868693908391439762813298718271a8519460a940a640924098baa8b9a9b6a0868693908381329871867185718271a851802198baa8b9b6a9a9b68132987185718271a85198baa8b9b6a9a9b697628132987185718271a851a9409240b6a9a9b691439762813285718271a051a8609460a940a64092407164a154a05486726372607276427342a1426142a0427042405154214321
private theorem box21891_2_gram28_checked : box21891_2_gram28.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram28_run (by decide +kernel)

private def box21891_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram27_right.bind (run row21891Orientation.signs 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072976270428271a051405165419460a9409240a154904354328132867153718271a05194607164a1549043867263726072764273426142a0427042405154214321))).map Grid.toRows)
private def box21891_2_gram29_run0 : Option (Grid 12) := box21891_2_gram29_run0Rows.map Grid.ofRows
private theorem box21891_2_gram29_run0_eq : (box21891_2_gram27_right.bind (run row21891Orientation.signs 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072976270428271a051405165419460a9409240a154904354328132867153718271a05194607164a1549043867263726072764273426142a0427042405154214321)) = box21891_2_gram29_run0 := by decide +kernel

private def box21891_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram29_run0.bind (run row21891Orientation.signs 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072))).map Grid.toRows)
private def box21891_2_gram29_run32 : Option (Grid 12) := box21891_2_gram29_run32Rows.map Grid.ofRows
private theorem box21891_2_gram29_run32_eq : (box21891_2_gram29_run0.bind (run row21891Orientation.signs 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072)) = box21891_2_gram29_run32 := by decide +kernel

private def box21891_2_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram29_run32.bind (run row21891Orientation.signs 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186))).map Grid.toRows)
private def box21891_2_gram29_run64 : Option (Grid 12) := box21891_2_gram29_run64Rows.map Grid.ofRows
private theorem box21891_2_gram29_run64_eq : (box21891_2_gram29_run32.bind (run row21891Orientation.signs 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186)) = box21891_2_gram29_run64 := by decide +kernel

private theorem box21891_2_gram29_run : box21891_2_gram27_right.bind (run row21891Orientation.signs 96 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072976270428271a051405165419460a9409240a154904354328132867153718271a05194607164a1549043867263726072764273426142a0427042405154214321) = box21891_2_gram29_run64 :=
  run_from_eq row21891Orientation.signs 32 64 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072976270428271a051405165419460a9409240a154904354328132867153718271a05194607164a1549043867263726072764273426142a0427042405154214321 box21891_2_gram29_run0_eq (run_from_eq row21891Orientation.signs 32 32 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072 box21891_2_gram29_run32_eq (box21891_2_gram29_run64_eq))

def box21891_2_gram29 : Tree 12 := .close 96 0x86a08690a860a64098baa8b9a9b880a6a086a86585a48693a851a051a940a64098baa8b9a9b885a6a186a08684938432a051a860a940a64098baa8b9a9b6a186a086a94098baa8b9b6a9a9b6a08698718671857198baa8b9b6a9a9b6914397628132a860a940924098baa8b9b6a9a9b698718671a8609460a940b6a991436072976270428271a051405165419460a9409240a154904354328132867153718271a05194607164a1549043867263726072764273426142a0427042405154214321
private theorem box21891_2_gram29_checked : box21891_2_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram29_run (by decide +kernel)

def box21891_2_gram27 : Tree 12 := .split 24 0xb6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a9b6b6a9a940946040515421617260727642a04270425432a341 2 4 (-71582690781998) box21891_2_gram28 box21891_2_gram29
private theorem box21891_2_gram27_checked : box21891_2_gram27.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram27_run box21891_2_gram27_left_eq box21891_2_gram27_right_eq box21891_2_gram28_checked box21891_2_gram29_checked

def box21891_2_gram23 : Tree 12 := .split 33 0x81328271732132107532813270328271a0518231732150212130321081322130321082312130321021303210437221303210a341432121303210a142827121303210 2 4 (-82748522953620) box21891_2_gram24 box21891_2_gram27
private theorem box21891_2_gram23_checked : box21891_2_gram23.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram23_run box21891_2_gram23_left_eq box21891_2_gram23_right_eq box21891_2_gram24_checked box21891_2_gram27_checked

def box21891_2_gram13 : Tree 12 := .split 0 0x0 1 2 (78145238784534) box21891_2_gram14 box21891_2_gram23
private theorem box21891_2_gram13_checked : box21891_2_gram13.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box21891_2_gram13_run box21891_2_gram13_left_eq box21891_2_gram13_right_eq box21891_2_gram14_checked box21891_2_gram23_checked

private def box21891_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642))).map Grid.toRows)
private def box21891_2_gram30_run0 : Option (Grid 12) := box21891_2_gram30_run0Rows.map Grid.ofRows
private theorem box21891_2_gram30_run0_eq : (box21891_2_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642)) = box21891_2_gram30_run0 := by decide +kernel

private theorem box21891_2_gram30_run : box21891_2_gram12_right.bind (run row21891Orientation.signs 3 0x764242767642) = box21891_2_gram30_run0 :=
  box21891_2_gram30_run0_eq

def box21891_2_gram30 : Tree 12 := .close 3 0x764242767642
private theorem box21891_2_gram30_checked : box21891_2_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram30_run (by decide +kernel)

def box21891_2_gram12 : Tree 12 := .split 0 0x0 2 4 (-60416858610375) box21891_2_gram13 box21891_2_gram30
theorem box21891_2_gram12_checked : box21891_2_gram12.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram12_run box21891_2_gram12_left_eq box21891_2_gram12_right_eq box21891_2_gram13_checked box21891_2_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
