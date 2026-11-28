module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21895 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21895_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21895Pattern row21895Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box21895_6_start : Option (Grid 12) := box21895_6_startRows.map Grid.ofRows
private theorem box21895_6_start_eq : (some (angleStart row21895Pattern row21895Cuts (208221114021707, 208590549928640))) = box21895_6_start := by decide +kernel

private def box21895_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_start.bind (run row21895Orientation.signs 9 0x21303210706421539562a042438153718531))).map Grid.toRows)
private def box21895_6_gram0_run0 : Option (Grid 12) := box21895_6_gram0_run0Rows.map Grid.ofRows
private theorem box21895_6_gram0_run0_eq : (box21895_6_start.bind (run row21895Orientation.signs 9 0x21303210706421539562a042438153718531)) = box21895_6_gram0_run0 := by decide +kernel

private theorem box21895_6_gram0_run : box21895_6_start.bind (run row21895Orientation.signs 9 0x21303210706421539562a042438153718531) = box21895_6_gram0_run0 :=
  box21895_6_gram0_run0_eq

private def box21895_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_6_gram0_run0 0 0 1 2 (86088437738243) false).map Grid.toRows)
private def box21895_6_gram0_left : Option (Grid 12) := box21895_6_gram0_leftRows.map Grid.ofRows
private theorem box21895_6_gram0_left_eq : splitChild? row21895Orientation.signs box21895_6_gram0_run0 0 0 1 2 (86088437738243) false = box21895_6_gram0_left := by decide +kernel

private def box21895_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_6_gram0_run0 0 0 1 2 (86088437738243) true).map Grid.toRows)
private def box21895_6_gram0_right : Option (Grid 12) := box21895_6_gram0_rightRows.map Grid.ofRows
private theorem box21895_6_gram0_right_eq : splitChild? row21895Orientation.signs box21895_6_gram0_run0 0 0 1 2 (86088437738243) true = box21895_6_gram0_right := by decide +kernel

private def box21895_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram0_left.bind (run row21895Orientation.signs 32 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a1427042543253714351405143215021946032107164215390436072734261427042543253714351405143219460321071642153904360727342614270425432432194603210215340515431532143215021215361726072704254324351325154215321))).map Grid.toRows)
private def box21895_6_gram1_run0 : Option (Grid 12) := box21895_6_gram1_run0Rows.map Grid.ofRows
private theorem box21895_6_gram1_run0_eq : (box21895_6_gram0_left.bind (run row21895Orientation.signs 32 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a1427042543253714351405143215021946032107164215390436072734261427042543253714351405143219460321071642153904360727342614270425432432194603210215340515431532143215021215361726072704254324351325154215321)) = box21895_6_gram1_run0 := by decide +kernel

private def box21895_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram1_run0.bind (run row21895Orientation.signs 32 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a14270425432537143514051432150219460321071642153904360727342614270425432))).map Grid.toRows)
private def box21895_6_gram1_run32 : Option (Grid 12) := box21895_6_gram1_run32Rows.map Grid.ofRows
private theorem box21895_6_gram1_run32_eq : (box21895_6_gram1_run0.bind (run row21895Orientation.signs 32 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a14270425432537143514051432150219460321071642153904360727342614270425432)) = box21895_6_gram1_run32 := by decide +kernel

private def box21895_6_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram1_run32.bind (run row21895Orientation.signs 18 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042))).map Grid.toRows)
private def box21895_6_gram1_run64 : Option (Grid 12) := box21895_6_gram1_run64Rows.map Grid.ofRows
private theorem box21895_6_gram1_run64_eq : (box21895_6_gram1_run32.bind (run row21895Orientation.signs 18 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042)) = box21895_6_gram1_run64 := by decide +kernel

private theorem box21895_6_gram1_run : box21895_6_gram0_left.bind (run row21895Orientation.signs 82 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a1427042543253714351405143215021946032107164215390436072734261427042543253714351405143219460321071642153904360727342614270425432432194603210215340515431532143215021215361726072704254324351325154215321) = box21895_6_gram1_run64 :=
  run_from_eq row21895Orientation.signs 32 50 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a1427042543253714351405143215021946032107164215390436072734261427042543253714351405143219460321071642153904360727342614270425432432194603210215340515431532143215021215361726072704254324351325154215321 box21895_6_gram1_run0_eq (run_from_eq row21895Orientation.signs 32 18 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a14270425432537143514051432150219460321071642153904360727342614270425432 box21895_6_gram1_run32_eq (box21895_6_gram1_run64_eq))

private def box21895_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_6_gram1_run64 0 0 1 2 (70965168836693) false).map Grid.toRows)
private def box21895_6_gram1_left : Option (Grid 12) := box21895_6_gram1_leftRows.map Grid.ofRows
private theorem box21895_6_gram1_left_eq : splitChild? row21895Orientation.signs box21895_6_gram1_run64 0 0 1 2 (70965168836693) false = box21895_6_gram1_left := by decide +kernel

private def box21895_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_6_gram1_run64 0 0 1 2 (70965168836693) true).map Grid.toRows)
private def box21895_6_gram1_right : Option (Grid 12) := box21895_6_gram1_rightRows.map Grid.ofRows
private theorem box21895_6_gram1_right_eq : splitChild? row21895Orientation.signs box21895_6_gram1_run64 0 0 1 2 (70965168836693) true = box21895_6_gram1_right := by decide +kernel

private def box21895_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram1_left.bind (run row21895Orientation.signs 24 0x98baa8b9a9b8a954a8548493987385739863946398539543637273428532543282714351325154315421532143219760))).map Grid.toRows)
private def box21895_6_gram2_run0 : Option (Grid 12) := box21895_6_gram2_run0Rows.map Grid.ofRows
private theorem box21895_6_gram2_run0_eq : (box21895_6_gram1_left.bind (run row21895Orientation.signs 24 0x98baa8b9a9b8a954a8548493987385739863946398539543637273428532543282714351325154315421532143219760)) = box21895_6_gram2_run0 := by decide +kernel

private theorem box21895_6_gram2_run : box21895_6_gram1_left.bind (run row21895Orientation.signs 24 0x98baa8b9a9b8a954a8548493987385739863946398539543637273428532543282714351325154315421532143219760) = box21895_6_gram2_run0 :=
  box21895_6_gram2_run0_eq

def box21895_6_gram2 : Tree 12 := .close 24 0x98baa8b9a9b8a954a8548493987385739863946398539543637273428532543282714351325154315421532143219760
private theorem box21895_6_gram2_checked : box21895_6_gram2.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box21895_6_gram2_run (by decide +kernel)

private def box21895_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram1_right.bind (run row21895Orientation.signs 32 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271a0516541b690976094609160a940a640b386b0867164a154a054b083987391739043607273426342614270427532803282714051542153214321502194603210))).map Grid.toRows)
private def box21895_6_gram3_run0 : Option (Grid 12) := box21895_6_gram3_run0Rows.map Grid.ofRows
private theorem box21895_6_gram3_run0_eq : (box21895_6_gram1_right.bind (run row21895Orientation.signs 32 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271a0516541b690976094609160a940a640b386b0867164a154a054b083987391739043607273426342614270427532803282714051542153214321502194603210)) = box21895_6_gram3_run0 := by decide +kernel

private def box21895_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram3_run0.bind (run row21895Orientation.signs 32 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271))).map Grid.toRows)
private def box21895_6_gram3_run32 : Option (Grid 12) := box21895_6_gram3_run32Rows.map Grid.ofRows
private theorem box21895_6_gram3_run32_eq : (box21895_6_gram3_run0.bind (run row21895Orientation.signs 32 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271)) = box21895_6_gram3_run32 := by decide +kernel

private def box21895_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram3_run32.bind (run row21895Orientation.signs 12 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6))).map Grid.toRows)
private def box21895_6_gram3_run64 : Option (Grid 12) := box21895_6_gram3_run64Rows.map Grid.ofRows
private theorem box21895_6_gram3_run64_eq : (box21895_6_gram3_run32.bind (run row21895Orientation.signs 12 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6)) = box21895_6_gram3_run64 := by decide +kernel

private theorem box21895_6_gram3_run : box21895_6_gram1_right.bind (run row21895Orientation.signs 76 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271a0516541b690976094609160a940a640b386b0867164a154a054b083987391739043607273426342614270427532803282714051542153214321502194603210) = box21895_6_gram3_run64 :=
  run_from_eq row21895Orientation.signs 32 44 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271a0516541b690976094609160a940a640b386b0867164a154a054b083987391739043607273426342614270427532803282714051542153214321502194603210 box21895_6_gram3_run0_eq (run_from_eq row21895Orientation.signs 32 12 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271 box21895_6_gram3_run32_eq (box21895_6_gram3_run64_eq))

def box21895_6_gram3 : Tree 12 := .close 76 0xa851a150813085baa8b9a0b980b9b5a9b0a9a9b8a8b6b0a6b586b086a865958395439043853280329871867185718271b690976094609160a940a64098baa8b9a865b065b583b08390438532753281329871867185718271a0516541b690976094609160a940a640b386b0867164a154a054b083987391739043607273426342614270427532803282714051542153214321502194603210
private theorem box21895_6_gram3_checked : box21895_6_gram3.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box21895_6_gram3_run (by decide +kernel)

def box21895_6_gram1 : Tree 12 := .split 82 0xb6a9b386716490436072734261427042435140515021a9609460a9402153904360727042543253714351a0514051432150219460321021539043607273426342a1427042543253714351405143215021946032107164215390436072734261427042543253714351405143219460321071642153904360727342614270425432432194603210215340515431532143215021215361726072704254324351325154215321 1 2 (70965168836693) box21895_6_gram2 box21895_6_gram3
private theorem box21895_6_gram1_checked : box21895_6_gram1.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box21895_6_gram1_run box21895_6_gram1_left_eq box21895_6_gram1_right_eq box21895_6_gram2_checked box21895_6_gram3_checked

private def box21895_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram0_right.bind (run row21895Orientation.signs 22 0x9460b38691636372607261427042405154217321502121303210b6a921303210a14271425431432121303210))).map Grid.toRows)
private def box21895_6_gram4_run0 : Option (Grid 12) := box21895_6_gram4_run0Rows.map Grid.ofRows
private theorem box21895_6_gram4_run0_eq : (box21895_6_gram0_right.bind (run row21895Orientation.signs 22 0x9460b38691636372607261427042405154217321502121303210b6a921303210a14271425431432121303210)) = box21895_6_gram4_run0 := by decide +kernel

private theorem box21895_6_gram4_run : box21895_6_gram0_right.bind (run row21895Orientation.signs 22 0x9460b38691636372607261427042405154217321502121303210b6a921303210a14271425431432121303210) = box21895_6_gram4_run0 :=
  box21895_6_gram4_run0_eq

private def box21895_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_6_gram4_run0 0 0 1 2 (95969705495567) false).map Grid.toRows)
private def box21895_6_gram4_left : Option (Grid 12) := box21895_6_gram4_leftRows.map Grid.ofRows
private theorem box21895_6_gram4_left_eq : splitChild? row21895Orientation.signs box21895_6_gram4_run0 0 0 1 2 (95969705495567) false = box21895_6_gram4_left := by decide +kernel

private def box21895_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_6_gram4_run0 0 0 1 2 (95969705495567) true).map Grid.toRows)
private def box21895_6_gram4_right : Option (Grid 12) := box21895_6_gram4_rightRows.map Grid.ofRows
private theorem box21895_6_gram4_right_eq : splitChild? row21895Orientation.signs box21895_6_gram4_run0 0 0 1 2 (95969705495567) true = box21895_6_gram4_right := by decide +kernel

private def box21895_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram4_left.bind (run row21895Orientation.signs 26 0xb48585b4b5a4849398718571b4a0b49094608460a054b083917380739043714270427532a0514051542173215321432150213210))).map Grid.toRows)
private def box21895_6_gram5_run0 : Option (Grid 12) := box21895_6_gram5_run0Rows.map Grid.ofRows
private theorem box21895_6_gram5_run0_eq : (box21895_6_gram4_left.bind (run row21895Orientation.signs 26 0xb48585b4b5a4849398718571b4a0b49094608460a054b083917380739043714270427532a0514051542173215321432150213210)) = box21895_6_gram5_run0 := by decide +kernel

private theorem box21895_6_gram5_run : box21895_6_gram4_left.bind (run row21895Orientation.signs 26 0xb48585b4b5a4849398718571b4a0b49094608460a054b083917380739043714270427532a0514051542173215321432150213210) = box21895_6_gram5_run0 :=
  box21895_6_gram5_run0_eq

def box21895_6_gram5 : Tree 12 := .close 26 0xb48585b4b5a4849398718571b4a0b49094608460a054b083917380739043714270427532a0514051542173215321432150213210
private theorem box21895_6_gram5_checked : box21895_6_gram5.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21895_6_gram5_run (by decide +kernel)

private def box21895_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram4_right.bind (run row21895Orientation.signs 32 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b083857391738073986391639043657284726372607265427342714261427042a7327532813298718271a251a0514051a341853182315421732153214321502121303210))).map Grid.toRows)
private def box21895_6_gram6_run0 : Option (Grid 12) := box21895_6_gram6_run0Rows.map Grid.ofRows
private theorem box21895_6_gram6_run0_eq : (box21895_6_gram4_right.bind (run row21895Orientation.signs 32 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b083857391738073986391639043657284726372607265427342714261427042a7327532813298718271a251a0514051a341853182315421732153214321502121303210)) = box21895_6_gram6_run0 := by decide +kernel

private def box21895_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_6_gram6_run0.bind (run row21895Orientation.signs 27 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b0838573))).map Grid.toRows)
private def box21895_6_gram6_run32 : Option (Grid 12) := box21895_6_gram6_run32Rows.map Grid.ofRows
private theorem box21895_6_gram6_run32_eq : (box21895_6_gram6_run0.bind (run row21895Orientation.signs 27 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b0838573)) = box21895_6_gram6_run32 := by decide +kernel

private theorem box21895_6_gram6_run : box21895_6_gram4_right.bind (run row21895Orientation.signs 59 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b083857391738073986391639043657284726372607265427342714261427042a7327532813298718271a251a0514051a341853182315421732153214321502121303210) = box21895_6_gram6_run32 :=
  run_from_eq row21895Orientation.signs 32 27 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b083857391738073986391639043657284726372607265427342714261427042a7327532813298718271a251a0514051a341853182315421732153214321502121303210 box21895_6_gram6_run0_eq (box21895_6_gram6_run32_eq)

def box21895_6_gram6 : Tree 12 := .close 59 0xb094b0848493908398714051542143215021b4a0b4909760946084602130321098baa8b9b0868675a974a854a754a0548493b083857391738073986391639043657284726372607265427342714261427042a7327532813298718271a251a0514051a341853182315421732153214321502121303210
private theorem box21895_6_gram6_checked : box21895_6_gram6.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box21895_6_gram6_run (by decide +kernel)

def box21895_6_gram4 : Tree 12 := .split 22 0x9460b38691636372607261427042405154217321502121303210b6a921303210a14271425431432121303210 1 2 (95969705495567) box21895_6_gram5 box21895_6_gram6
private theorem box21895_6_gram4_checked : box21895_6_gram4.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21895_6_gram4_run box21895_6_gram4_left_eq box21895_6_gram4_right_eq box21895_6_gram5_checked box21895_6_gram6_checked

def box21895_6_gram0 : Tree 12 := .split 9 0x21303210706421539562a042438153718531 1 2 (86088437738243) box21895_6_gram1 box21895_6_gram4
private theorem box21895_6_gram0_checked : box21895_6_gram0.checkToFrom row21895Orientation.signs (fun _ => false) box21895_6_start = true :=
  Tree.checkToFrom_split_eq box21895_6_gram0_run box21895_6_gram0_left_eq box21895_6_gram0_right_eq box21895_6_gram1_checked box21895_6_gram4_checked

def box21895_6 : CoherenceTree 12 := .box box21895_6_gram0

theorem box21895_6_checked : box21895_6.withAngles row21895Pattern row21895Orientation.signs row21895Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21895Pattern) (s := row21895Orientation.signs) (cuts := row21895Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box21895_6_gram0)
    box21895_6_start_eq box21895_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
