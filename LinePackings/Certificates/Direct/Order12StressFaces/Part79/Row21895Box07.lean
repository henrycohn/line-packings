module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21895Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21895 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21895_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21895Pattern row21895Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box21895_7_start : Option (Grid 12) := box21895_7_startRows.map Grid.ofRows
private theorem box21895_7_start_eq : (some (angleStart row21895Pattern row21895Cuts (208590549928640, 208959985835573))) = box21895_7_start := by decide +kernel

private def box21895_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_start.bind (run row21895Orientation.signs 9 0xb38621303210706421534371853121303210))).map Grid.toRows)
private def box21895_7_gram0_run0 : Option (Grid 12) := box21895_7_gram0_run0Rows.map Grid.ofRows
private theorem box21895_7_gram0_run0_eq : (box21895_7_start.bind (run row21895Orientation.signs 9 0xb38621303210706421534371853121303210)) = box21895_7_gram0_run0 := by decide +kernel

private theorem box21895_7_gram0_run : box21895_7_start.bind (run row21895Orientation.signs 9 0xb38621303210706421534371853121303210) = box21895_7_gram0_run0 :=
  box21895_7_gram0_run0_eq

private def box21895_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_7_gram0_run0 0 0 1 2 (86925018051160) false).map Grid.toRows)
private def box21895_7_gram0_left : Option (Grid 12) := box21895_7_gram0_leftRows.map Grid.ofRows
private theorem box21895_7_gram0_left_eq : splitChild? row21895Orientation.signs box21895_7_gram0_run0 0 0 1 2 (86925018051160) false = box21895_7_gram0_left := by decide +kernel

private def box21895_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_7_gram0_run0 0 0 1 2 (86925018051160) true).map Grid.toRows)
private def box21895_7_gram0_right : Option (Grid 12) := box21895_7_gram0_rightRows.map Grid.ofRows
private theorem box21895_7_gram0_right_eq : splitChild? row21895Orientation.signs box21895_7_gram0_run0 0 0 1 2 (86925018051160) true = box21895_7_gram0_right := by decide +kernel

private def box21895_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram0_left.bind (run row21895Orientation.signs 32 0xb6a9b3867164904363726072614270424351405143219460a9402153904360727042543253714351a05140519460716460727342a14261427042543240515431432150212153617232515421))).map Grid.toRows)
private def box21895_7_gram1_run0 : Option (Grid 12) := box21895_7_gram1_run0Rows.map Grid.ofRows
private theorem box21895_7_gram1_run0_eq : (box21895_7_gram0_left.bind (run row21895Orientation.signs 32 0xb6a9b3867164904363726072614270424351405143219460a9402153904360727042543253714351a05140519460716460727342a14261427042543240515431432150212153617232515421)) = box21895_7_gram1_run0 := by decide +kernel

private def box21895_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram1_run0.bind (run row21895Orientation.signs 6 0xb6a9b3867164904363726072))).map Grid.toRows)
private def box21895_7_gram1_run32 : Option (Grid 12) := box21895_7_gram1_run32Rows.map Grid.ofRows
private theorem box21895_7_gram1_run32_eq : (box21895_7_gram1_run0.bind (run row21895Orientation.signs 6 0xb6a9b3867164904363726072)) = box21895_7_gram1_run32 := by decide +kernel

private theorem box21895_7_gram1_run : box21895_7_gram0_left.bind (run row21895Orientation.signs 38 0xb6a9b3867164904363726072614270424351405143219460a9402153904360727042543253714351a05140519460716460727342a14261427042543240515431432150212153617232515421) = box21895_7_gram1_run32 :=
  run_from_eq row21895Orientation.signs 32 6 0xb6a9b3867164904363726072614270424351405143219460a9402153904360727042543253714351a05140519460716460727342a14261427042543240515431432150212153617232515421 box21895_7_gram1_run0_eq (box21895_7_gram1_run32_eq)

private def box21895_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_7_gram1_run32 0 0 1 2 (71869896230818) false).map Grid.toRows)
private def box21895_7_gram1_left : Option (Grid 12) := box21895_7_gram1_leftRows.map Grid.ofRows
private theorem box21895_7_gram1_left_eq : splitChild? row21895Orientation.signs box21895_7_gram1_run32 0 0 1 2 (71869896230818) false = box21895_7_gram1_left := by decide +kernel

private def box21895_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_7_gram1_run32 0 0 1 2 (71869896230818) true).map Grid.toRows)
private def box21895_7_gram1_right : Option (Grid 12) := box21895_7_gram1_rightRows.map Grid.ofRows
private theorem box21895_7_gram1_right_eq : splitChild? row21895Orientation.signs box21895_7_gram1_run32 0 0 1 2 (71869896230818) true = box21895_7_gram1_right := by decide +kernel

private def box21895_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram1_left.bind (run row21895Orientation.signs 4 0x4210403232514321))).map Grid.toRows)
private def box21895_7_gram2_run0 : Option (Grid 12) := box21895_7_gram2_run0Rows.map Grid.ofRows
private theorem box21895_7_gram2_run0_eq : (box21895_7_gram1_left.bind (run row21895Orientation.signs 4 0x4210403232514321)) = box21895_7_gram2_run0 := by decide +kernel

private theorem box21895_7_gram2_run : box21895_7_gram1_left.bind (run row21895Orientation.signs 4 0x4210403232514321) = box21895_7_gram2_run0 :=
  box21895_7_gram2_run0_eq

def box21895_7_gram2 : Tree 12 := .close 4 0x4210403232514321
private theorem box21895_7_gram2_checked : box21895_7_gram2.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box21895_7_gram2_run (by decide +kernel)

private def box21895_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram1_right.bind (run row21895Orientation.signs 32 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690a860976094609160a940a640b386b0867164a154a054b0839873917390436072654273426342a142614270428132803282714051542153214321502194603210))).map Grid.toRows)
private def box21895_7_gram3_run0 : Option (Grid 12) := box21895_7_gram3_run0Rows.map Grid.ofRows
private theorem box21895_7_gram3_run0_eq : (box21895_7_gram1_right.bind (run row21895Orientation.signs 32 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690a860976094609160a940a640b386b0867164a154a054b0839873917390436072654273426342a142614270428132803282714051542153214321502194603210)) = box21895_7_gram3_run0 := by decide +kernel

private def box21895_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram3_run0.bind (run row21895Orientation.signs 32 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690))).map Grid.toRows)
private def box21895_7_gram3_run32 : Option (Grid 12) := box21895_7_gram3_run32Rows.map Grid.ofRows
private theorem box21895_7_gram3_run32_eq : (box21895_7_gram3_run0.bind (run row21895Orientation.signs 32 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690)) = box21895_7_gram3_run32 := by decide +kernel

private def box21895_7_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram3_run32.bind (run row21895Orientation.signs 32 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a49043))).map Grid.toRows)
private def box21895_7_gram3_run64 : Option (Grid 12) := box21895_7_gram3_run64Rows.map Grid.ofRows
private theorem box21895_7_gram3_run64_eq : (box21895_7_gram3_run32.bind (run row21895Orientation.signs 32 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a49043)) = box21895_7_gram3_run64 := by decide +kernel

private def box21895_7_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram3_run64.bind (run row21895Orientation.signs 1 0xb076))).map Grid.toRows)
private def box21895_7_gram3_run96 : Option (Grid 12) := box21895_7_gram3_run96Rows.map Grid.ofRows
private theorem box21895_7_gram3_run96_eq : (box21895_7_gram3_run64.bind (run row21895Orientation.signs 1 0xb076)) = box21895_7_gram3_run96 := by decide +kernel

private theorem box21895_7_gram3_run : box21895_7_gram1_right.bind (run row21895Orientation.signs 97 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690a860976094609160a940a640b386b0867164a154a054b0839873917390436072654273426342a142614270428132803282714051542153214321502194603210) = box21895_7_gram3_run96 :=
  run_from_eq row21895Orientation.signs 32 65 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690a860976094609160a940a640b386b0867164a154a054b0839873917390436072654273426342a142614270428132803282714051542153214321502194603210 box21895_7_gram3_run0_eq (run_from_eq row21895Orientation.signs 32 33 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690 box21895_7_gram3_run32_eq (run_from_eq row21895Orientation.signs 32 1 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a49043 box21895_7_gram3_run64_eq (box21895_7_gram3_run96_eq)))

def box21895_7_gram3 : Tree 12 := .close 97 0xb076b785b685b06585b4b5a4849385328432b781987186718271b4a0b790b690b49097609460916098baa8b9a0b9b0a9a9b6b0a6b586b186b086b1a5b065b5a490438532813280329871867185718271b690b490a860976094609160a940a64098baa8b9b065b193b583b083904385327532813280329871867185718271a051b690a860976094609160a940a640b386b0867164a154a054b0839873917390436072654273426342a142614270428132803282714051542153214321502194603210
private theorem box21895_7_gram3_checked : box21895_7_gram3.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box21895_7_gram3_run (by decide +kernel)

def box21895_7_gram1 : Tree 12 := .split 38 0xb6a9b3867164904363726072614270424351405143219460a9402153904360727042543253714351a05140519460716460727342a14261427042543240515431432150212153617232515421 1 2 (71869896230818) box21895_7_gram2 box21895_7_gram3
private theorem box21895_7_gram1_checked : box21895_7_gram1.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box21895_7_gram1_run box21895_7_gram1_left_eq box21895_7_gram1_right_eq box21895_7_gram2_checked box21895_7_gram3_checked

private def box21895_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram0_right.bind (run row21895Orientation.signs 32 0x9460b386b083637280726072704281328271405182315421732121303210b3866372813282717321502121303210b6a921303210b19391736172a142714254317321432121303210))).map Grid.toRows)
private def box21895_7_gram4_run0 : Option (Grid 12) := box21895_7_gram4_run0Rows.map Grid.ofRows
private theorem box21895_7_gram4_run0_eq : (box21895_7_gram0_right.bind (run row21895Orientation.signs 32 0x9460b386b083637280726072704281328271405182315421732121303210b3866372813282717321502121303210b6a921303210b19391736172a142714254317321432121303210)) = box21895_7_gram4_run0 := by decide +kernel

private def box21895_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram4_run0.bind (run row21895Orientation.signs 4 0x9460b386b0836372))).map Grid.toRows)
private def box21895_7_gram4_run32 : Option (Grid 12) := box21895_7_gram4_run32Rows.map Grid.ofRows
private theorem box21895_7_gram4_run32_eq : (box21895_7_gram4_run0.bind (run row21895Orientation.signs 4 0x9460b386b0836372)) = box21895_7_gram4_run32 := by decide +kernel

private theorem box21895_7_gram4_run : box21895_7_gram0_right.bind (run row21895Orientation.signs 36 0x9460b386b083637280726072704281328271405182315421732121303210b3866372813282717321502121303210b6a921303210b19391736172a142714254317321432121303210) = box21895_7_gram4_run32 :=
  run_from_eq row21895Orientation.signs 32 4 0x9460b386b083637280726072704281328271405182315421732121303210b3866372813282717321502121303210b6a921303210b19391736172a142714254317321432121303210 box21895_7_gram4_run0_eq (box21895_7_gram4_run32_eq)

private def box21895_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_7_gram4_run32 0 0 1 2 (96742560699487) false).map Grid.toRows)
private def box21895_7_gram4_left : Option (Grid 12) := box21895_7_gram4_leftRows.map Grid.ofRows
private theorem box21895_7_gram4_left_eq : splitChild? row21895Orientation.signs box21895_7_gram4_run32 0 0 1 2 (96742560699487) false = box21895_7_gram4_left := by decide +kernel

private def box21895_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21895Orientation.signs box21895_7_gram4_run32 0 0 1 2 (96742560699487) true).map Grid.toRows)
private def box21895_7_gram4_right : Option (Grid 12) := box21895_7_gram4_rightRows.map Grid.ofRows
private theorem box21895_7_gram4_right_eq : splitChild? row21895Orientation.signs box21895_7_gram4_run32 0 0 1 2 (96742560699487) true = box21895_7_gram4_right := by decide +kernel

private def box21895_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram4_left.bind (run row21895Orientation.signs 32 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b49094608460b1a57164a154a054b583b083917380739863b163904363727342614270428532753281328271a05185318231542173215321432150214021b6903210))).map Grid.toRows)
private def box21895_7_gram5_run0 : Option (Grid 12) := box21895_7_gram5_run0Rows.map Grid.ofRows
private theorem box21895_7_gram5_run0_eq : (box21895_7_gram4_left.bind (run row21895Orientation.signs 32 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b49094608460b1a57164a154a054b583b083917380739863b163904363727342614270428532753281328271a05185318231542173215321432150214021b6903210)) = box21895_7_gram5_run0 := by decide +kernel

private def box21895_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram5_run0.bind (run row21895Orientation.signs 13 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b490))).map Grid.toRows)
private def box21895_7_gram5_run32 : Option (Grid 12) := box21895_7_gram5_run32Rows.map Grid.ofRows
private theorem box21895_7_gram5_run32_eq : (box21895_7_gram5_run0.bind (run row21895Orientation.signs 13 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b490)) = box21895_7_gram5_run32 := by decide +kernel

private theorem box21895_7_gram5_run : box21895_7_gram4_left.bind (run row21895Orientation.signs 45 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b49094608460b1a57164a154a054b583b083917380739863b163904363727342614270428532753281328271a05185318231542173215321432150214021b6903210) = box21895_7_gram5_run32 :=
  run_from_eq row21895Orientation.signs 32 13 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b49094608460b1a57164a154a054b583b083917380739863b163904363727342614270428532753281328271a05185318231542173215321432150214021b6903210 box21895_7_gram5_run0_eq (box21895_7_gram5_run32_eq)

def box21895_7_gram5 : Tree 12 := .close 45 0xb78585b4b7a4b5a4b5848493b78198718571a751b4a0b790b49094608460b1a57164a154a054b583b083917380739863b163904363727342614270428532753281328271a05185318231542173215321432150214021b6903210
private theorem box21895_7_gram5_checked : box21895_7_gram5.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box21895_7_gram5_run (by decide +kernel)

private def box21895_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b08484328271a0518231403143215021b4a0b4909460846021303210b086a154a05480739043867281328271a051823140315421732143215021b69021303210))).map Grid.toRows)
private def box21895_7_gram6_run0 : Option (Grid 12) := box21895_7_gram6_run0Rows.map Grid.ofRows
private theorem box21895_7_gram6_run0_eq : (box21895_7_gram4_right.bind (run row21895Orientation.signs 32 0xb0a4b08484328271a0518231403143215021b4a0b4909460846021303210b086a154a05480739043867281328271a051823140315421732143215021b69021303210)) = box21895_7_gram6_run0 := by decide +kernel

private def box21895_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21895_7_gram6_run0.bind (run row21895Orientation.signs 1 0xb0a4))).map Grid.toRows)
private def box21895_7_gram6_run32 : Option (Grid 12) := box21895_7_gram6_run32Rows.map Grid.ofRows
private theorem box21895_7_gram6_run32_eq : (box21895_7_gram6_run0.bind (run row21895Orientation.signs 1 0xb0a4)) = box21895_7_gram6_run32 := by decide +kernel

private theorem box21895_7_gram6_run : box21895_7_gram4_right.bind (run row21895Orientation.signs 33 0xb0a4b08484328271a0518231403143215021b4a0b4909460846021303210b086a154a05480739043867281328271a051823140315421732143215021b69021303210) = box21895_7_gram6_run32 :=
  run_from_eq row21895Orientation.signs 32 1 0xb0a4b08484328271a0518231403143215021b4a0b4909460846021303210b086a154a05480739043867281328271a051823140315421732143215021b69021303210 box21895_7_gram6_run0_eq (box21895_7_gram6_run32_eq)

def box21895_7_gram6 : Tree 12 := .close 33 0xb0a4b08484328271a0518231403143215021b4a0b4909460846021303210b086a154a05480739043867281328271a051823140315421732143215021b69021303210
private theorem box21895_7_gram6_checked : box21895_7_gram6.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box21895_7_gram6_run (by decide +kernel)

def box21895_7_gram4 : Tree 12 := .split 36 0x9460b386b083637280726072704281328271405182315421732121303210b3866372813282717321502121303210b6a921303210b19391736172a142714254317321432121303210 1 2 (96742560699487) box21895_7_gram5 box21895_7_gram6
private theorem box21895_7_gram4_checked : box21895_7_gram4.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box21895_7_gram4_run box21895_7_gram4_left_eq box21895_7_gram4_right_eq box21895_7_gram5_checked box21895_7_gram6_checked

def box21895_7_gram0 : Tree 12 := .split 9 0xb38621303210706421534371853121303210 1 2 (86925018051160) box21895_7_gram1 box21895_7_gram4
private theorem box21895_7_gram0_checked : box21895_7_gram0.checkToFrom row21895Orientation.signs (fun _ => false) box21895_7_start = true :=
  Tree.checkToFrom_split_eq box21895_7_gram0_run box21895_7_gram0_left_eq box21895_7_gram0_right_eq box21895_7_gram1_checked box21895_7_gram4_checked

def box21895_7 : CoherenceTree 12 := .box box21895_7_gram0

theorem box21895_7_checked : box21895_7.withAngles row21895Pattern row21895Orientation.signs row21895Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21895Pattern) (s := row21895Orientation.signs) (cuts := row21895Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box21895_7_gram0)
    box21895_7_start_eq box21895_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
