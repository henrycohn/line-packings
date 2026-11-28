module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box221.Bounds

/-! # Motion replay on coherence interval 221
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box221_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram70_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box221_gram80_run0 : Option (Grid 12) := box221_gram80_run0Rows.map Grid.ofRows
private theorem box221_gram80_run0_eq : (box221_gram70_right.bind (run (encodedSigns sides) 1 0x9853)) = box221_gram80_run0 := by decide +kernel

private theorem box221_gram80_run : box221_gram70_right.bind (run (encodedSigns sides) 1 0x9853) = box221_gram80_run0 :=
  box221_gram80_run0_eq

private def box221_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram80_run0 0 0 1 3 (91875011463862) false).map Grid.toRows)
private def box221_gram80_left : Option (Grid 12) := box221_gram80_leftRows.map Grid.ofRows
private theorem box221_gram80_left_eq : splitChild? (encodedSigns sides) box221_gram80_run0 0 0 1 3 (91875011463862) false = box221_gram80_left := by decide +kernel

private def box221_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram80_run0 0 0 1 3 (91875011463862) true).map Grid.toRows)
private def box221_gram80_right : Option (Grid 12) := box221_gram80_rightRows.map Grid.ofRows
private theorem box221_gram80_right_eq : splitChild? (encodedSigns sides) box221_gram80_run0 0 0 1 3 (91875011463862) true = box221_gram80_right := by decide +kernel

private def box221_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box221_gram81_run0 : Option (Grid 12) := box221_gram81_run0Rows.map Grid.ofRows
private theorem box221_gram81_run0_eq : (box221_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box221_gram81_run0 := by decide +kernel

private theorem box221_gram81_run : box221_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box221_gram81_run0 :=
  box221_gram81_run0_eq

private def box221_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram81_run0 0 0 3 5 (-81791464622074) false).map Grid.toRows)
private def box221_gram81_left : Option (Grid 12) := box221_gram81_leftRows.map Grid.ofRows
private theorem box221_gram81_left_eq : splitChild? (encodedSigns sides) box221_gram81_run0 0 0 3 5 (-81791464622074) false = box221_gram81_left := by decide +kernel

private def box221_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram81_run0 0 0 3 5 (-81791464622074) true).map Grid.toRows)
private def box221_gram81_right : Option (Grid 12) := box221_gram81_rightRows.map Grid.ofRows
private theorem box221_gram81_right_eq : splitChild? (encodedSigns sides) box221_gram81_run0 0 0 3 5 (-81791464622074) true = box221_gram81_right := by decide +kernel

private def box221_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram81_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a66381a7508195915375909183908398538153a0535031))).map Grid.toRows)
private def box221_gram82_run0 : Option (Grid 12) := box221_gram82_run0Rows.map Grid.ofRows
private theorem box221_gram82_run0_eq : (box221_gram81_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a66381a7508195915375909183908398538153a0535031)) = box221_gram82_run0 := by decide +kernel

private def box221_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram82_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a66381a7508195))).map Grid.toRows)
private def box221_gram82_run8 : Option (Grid 12) := box221_gram82_run8Rows.map Grid.ofRows
private theorem box221_gram82_run8_eq : (box221_gram82_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a66381a7508195)) = box221_gram82_run8 := by decide +kernel

private theorem box221_gram82_run : box221_gram81_left.bind (run (encodedSigns sides) 16 0x43a6643143a6643143a66381a7508195915375909183908398538153a0535031) = box221_gram82_run8 :=
  run_from_eq (encodedSigns sides) 8 8 0x43a6643143a6643143a66381a7508195915375909183908398538153a0535031 box221_gram82_run0_eq (box221_gram82_run8_eq)

private def box221_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram82_run8 0 0 1 3 (81267037211125) false).map Grid.toRows)
private def box221_gram82_left : Option (Grid 12) := box221_gram82_leftRows.map Grid.ofRows
private theorem box221_gram82_left_eq : splitChild? (encodedSigns sides) box221_gram82_run8 0 0 1 3 (81267037211125) false = box221_gram82_left := by decide +kernel

private def box221_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram82_run8 0 0 1 3 (81267037211125) true).map Grid.toRows)
private def box221_gram82_right : Option (Grid 12) := box221_gram82_rightRows.map Grid.ofRows
private theorem box221_gram82_right_eq : splitChild? (encodedSigns sides) box221_gram82_run8 0 0 1 3 (81267037211125) true = box221_gram82_right := by decide +kernel

private def box221_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram82_left.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310))).map Grid.toRows)
private def box221_gram83_run0 : Option (Grid 12) := box221_gram83_run0Rows.map Grid.ofRows
private theorem box221_gram83_run0_eq : (box221_gram82_left.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310)) = box221_gram83_run0 := by decide +kernel

private def box221_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram83_run0.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a4))).map Grid.toRows)
private def box221_gram83_run8 : Option (Grid 12) := box221_gram83_run8Rows.map Grid.ofRows
private theorem box221_gram83_run8_eq : (box221_gram83_run0.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a4)) = box221_gram83_run8 := by decide +kernel

private def box221_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram83_run8.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731))).map Grid.toRows)
private def box221_gram83_run16 : Option (Grid 12) := box221_gram83_run16Rows.map Grid.ofRows
private theorem box221_gram83_run16_eq : (box221_gram83_run8.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731)) = box221_gram83_run16 := by decide +kernel

private def box221_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram83_run16.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540))).map Grid.toRows)
private def box221_gram83_run24 : Option (Grid 12) := box221_gram83_run24Rows.map Grid.ofRows
private theorem box221_gram83_run24_eq : (box221_gram83_run16.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540)) = box221_gram83_run24 := by decide +kernel

private def box221_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram83_run24.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a4715491738053))).map Grid.toRows)
private def box221_gram83_run32 : Option (Grid 12) := box221_gram83_run32Rows.map Grid.ofRows
private theorem box221_gram83_run32_eq : (box221_gram83_run24.bind (run (encodedSigns sides) 8 0x73107154708273418731753175407130731043a6819573a4715491738053)) = box221_gram83_run32 := by decide +kernel

private def box221_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram83_run32.bind (run (encodedSigns sides) 7 0x7310715470827341873175317540))).map Grid.toRows)
private def box221_gram83_run40 : Option (Grid 12) := box221_gram83_run40Rows.map Grid.ofRows
private theorem box221_gram83_run40_eq : (box221_gram83_run32.bind (run (encodedSigns sides) 7 0x7310715470827341873175317540)) = box221_gram83_run40 := by decide +kernel

private theorem box221_gram83_run : box221_gram82_left.bind (run (encodedSigns sides) 47 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310) = box221_gram83_run40 :=
  run_from_eq (encodedSigns sides) 8 39 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310 box221_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 31 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a4 box221_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 23 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731 box221_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 15 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540 box221_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 7 0x73107154708273418731753175407130731043a6819573a4715491738053 box221_gram83_run32_eq (box221_gram83_run40_eq)))))

def box221_gram83 : Tree 12 := .close 47 0x73107154708273418731753175407130731043a6819573a471549173805371437082504187317531643140317540731043a673a463a471547082a7318731753164314031759043a6819573a463a473949083915380534351643150316310
private theorem box221_gram83_checked : box221_gram83.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram82_left = true :=
  Tree.checkToFrom_close_eq box221_gram83_run (by decide +kernel)

private def box221_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram82_right.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box221_gram84_run0 : Option (Grid 12) := box221_gram84_run0Rows.map Grid.ofRows
private theorem box221_gram84_run0_eq : (box221_gram82_right.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310)) = box221_gram84_run0 := by decide +kernel

private def box221_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run0.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a4908381538053))).map Grid.toRows)
private def box221_gram84_run8 : Option (Grid 12) := box221_gram84_run8Rows.map Grid.ofRows
private theorem box221_gram84_run8_eq : (box221_gram84_run0.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a4908381538053)) = box221_gram84_run8 := by decide +kernel

private def box221_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run8.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a47154708263818731))).map Grid.toRows)
private def box221_gram84_run16 : Option (Grid 12) := box221_gram84_run16Rows.map Grid.ofRows
private theorem box221_gram84_run16_eq : (box221_gram84_run8.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a47154708263818731)) = box221_gram84_run16 := by decide +kernel

private def box221_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run16.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a0437082873164314031))).map Grid.toRows)
private def box221_gram84_run24 : Option (Grid 12) := box221_gram84_run24Rows.map Grid.ofRows
private theorem box221_gram84_run24_eq : (box221_gram84_run16.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a0437082873164314031)) = box221_gram84_run24 := by decide +kernel

private def box221_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run24.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a75075407310))).map Grid.toRows)
private def box221_gram84_run32 : Option (Grid 12) := box221_gram84_run32Rows.map Grid.ofRows
private theorem box221_gram84_run32_eq : (box221_gram84_run24.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a75075407310)) = box221_gram84_run32 := by decide +kernel

private def box221_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run32.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a5747154))).map Grid.toRows)
private def box221_gram84_run40 : Option (Grid 12) := box221_gram84_run40Rows.map Grid.ofRows
private theorem box221_gram84_run40_eq : (box221_gram84_run32.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a5747154)) = box221_gram84_run40 := by decide +kernel

private def box221_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run40.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793))).map Grid.toRows)
private def box221_gram84_run48 : Option (Grid 12) := box221_gram84_run48Rows.map Grid.ofRows
private theorem box221_gram84_run48_eq : (box221_gram84_run40.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793)) = box221_gram84_run48 := by decide +kernel

private def box221_gram84_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run48.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a9537082))).map Grid.toRows)
private def box221_gram84_run56 : Option (Grid 12) := box221_gram84_run56Rows.map Grid.ofRows
private theorem box221_gram84_run56_eq : (box221_gram84_run48.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9537310a5747154a793a9537082)) = box221_gram84_run56 := by decide +kernel

private def box221_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram84_run56.bind (run (encodedSigns sides) 3 0x40a9a9b797a3))).map Grid.toRows)
private def box221_gram84_run64 : Option (Grid 12) := box221_gram84_run64Rows.map Grid.ofRows
private theorem box221_gram84_run64_eq : (box221_gram84_run56.bind (run (encodedSigns sides) 3 0x40a9a9b797a3)) = box221_gram84_run64 := by decide +kernel

private theorem box221_gram84_run : box221_gram82_right.bind (run (encodedSigns sides) 67 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310) = box221_gram84_run64 :=
  run_from_eq (encodedSigns sides) 8 59 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310 box221_gram84_run0_eq (run_from_eq (encodedSigns sides) 8 51 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a4908381538053 box221_gram84_run8_eq (run_from_eq (encodedSigns sides) 8 43 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a47154708263818731 box221_gram84_run16_eq (run_from_eq (encodedSigns sides) 8 35 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a0437082873164314031 box221_gram84_run24_eq (run_from_eq (encodedSigns sides) 8 27 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a75075407310 box221_gram84_run32_eq (run_from_eq (encodedSigns sides) 8 19 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a5747154 box221_gram84_run40_eq (run_from_eq (encodedSigns sides) 8 11 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793 box221_gram84_run48_eq (run_from_eq (encodedSigns sides) 8 3 0x40a9a9b797a3a793a9537310a5747154a793a9537082 box221_gram84_run56_eq (box221_gram84_run64_eq))))))))

def box221_gram84 : Tree 12 := .close 67 0x40a9a9b797a3a793a9537310a5747154a793a95370827590975075407310a5747154a7938793a953708275907540731073a4a574715487937082873140317590a7507540731043a673a47154a04370828731643140317590754043a673a4715470826381873164314031759043a673a490838153805363814351a73164315031a13073106310
private theorem box221_gram84_checked : box221_gram84.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram82_right = true :=
  Tree.checkToFrom_close_eq box221_gram84_run (by decide +kernel)

def box221_gram82 : Tree 12 := .split 16 0x43a6643143a6643143a66381a7508195915375909183908398538153a0535031 1 3 (81267037211125) box221_gram83 box221_gram84
private theorem box221_gram82_checked : box221_gram82.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram81_left = true :=
  Tree.checkToFrom_split_eq box221_gram82_run box221_gram82_left_eq box221_gram82_right_eq box221_gram83_checked box221_gram84_checked

private def box221_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram81_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a68195915363816431739491839083a95398538153805343515031))).map Grid.toRows)
private def box221_gram85_run0 : Option (Grid 12) := box221_gram85_run0Rows.map Grid.ofRows
private theorem box221_gram85_run0_eq : (box221_gram81_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a68195915363816431739491839083a95398538153805343515031)) = box221_gram85_run0 := by decide +kernel

private def box221_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a681959153638164317394))).map Grid.toRows)
private def box221_gram85_run8 : Option (Grid 12) := box221_gram85_run8Rows.map Grid.ofRows
private theorem box221_gram85_run8_eq : (box221_gram85_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a681959153638164317394)) = box221_gram85_run8 := by decide +kernel

private def box221_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a6))).map Grid.toRows)
private def box221_gram85_run16 : Option (Grid 12) := box221_gram85_run16Rows.map Grid.ofRows
private theorem box221_gram85_run16_eq : (box221_gram85_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a6)) = box221_gram85_run16 := by decide +kernel

private def box221_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a4))).map Grid.toRows)
private def box221_gram85_run24 : Option (Grid 12) := box221_gram85_run24Rows.map Grid.ofRows
private theorem box221_gram85_run24_eq : (box221_gram85_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a4)) = box221_gram85_run24 := by decide +kernel

private def box221_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a4))).map Grid.toRows)
private def box221_gram85_run32 : Option (Grid 12) := box221_gram85_run32Rows.map Grid.ofRows
private theorem box221_gram85_run32_eq : (box221_gram85_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a4)) = box221_gram85_run32 := by decide +kernel

private def box221_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a471549173753164317310))).map Grid.toRows)
private def box221_gram85_run40 : Option (Grid 12) := box221_gram85_run40Rows.map Grid.ofRows
private theorem box221_gram85_run40_eq : (box221_gram85_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a471549173753164317310)) = box221_gram85_run40 := by decide +kernel

private def box221_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_run40.bind (run (encodedSigns sides) 1 0x43a6))).map Grid.toRows)
private def box221_gram85_run48 : Option (Grid 12) := box221_gram85_run48Rows.map Grid.ofRows
private theorem box221_gram85_run48_eq : (box221_gram85_run40.bind (run (encodedSigns sides) 1 0x43a6)) = box221_gram85_run48 := by decide +kernel

private theorem box221_gram85_run : box221_gram81_right.bind (run (encodedSigns sides) 49 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a68195915363816431739491839083a95398538153805343515031) = box221_gram85_run48 :=
  run_from_eq (encodedSigns sides) 8 41 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a68195915363816431739491839083a95398538153805343515031 box221_gram85_run0_eq (run_from_eq (encodedSigns sides) 8 33 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a681959153638164317394 box221_gram85_run8_eq (run_from_eq (encodedSigns sides) 8 25 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a6 box221_gram85_run16_eq (run_from_eq (encodedSigns sides) 8 17 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a4 box221_gram85_run24_eq (run_from_eq (encodedSigns sides) 8 9 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a4 box221_gram85_run32_eq (run_from_eq (encodedSigns sides) 8 1 0x43a6819573a463a471549173753164317310 box221_gram85_run40_eq (box221_gram85_run48_eq))))))

private def box221_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram85_run48 0 0 1 3 (81267037211125) false).map Grid.toRows)
private def box221_gram85_left : Option (Grid 12) := box221_gram85_leftRows.map Grid.ofRows
private theorem box221_gram85_left_eq : splitChild? (encodedSigns sides) box221_gram85_run48 0 0 1 3 (81267037211125) false = box221_gram85_left := by decide +kernel

private def box221_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram85_run48 0 0 1 3 (81267037211125) true).map Grid.toRows)
private def box221_gram85_right : Option (Grid 12) := box221_gram85_rightRows.map Grid.ofRows
private theorem box221_gram85_right_eq : splitChild? (encodedSigns sides) box221_gram85_run48 0 0 1 3 (81267037211125) true = box221_gram85_right := by decide +kernel

private def box221_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_left.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a4715491a38053a14370824351873175316431803150316310))).map Grid.toRows)
private def box221_gram86_run0 : Option (Grid 12) := box221_gram86_run0Rows.map Grid.ofRows
private theorem box221_gram86_run0_eq : (box221_gram85_left.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a4715491a38053a14370824351873175316431803150316310)) = box221_gram86_run0 := by decide +kernel

private def box221_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram86_run0.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a4715491a38053a143))).map Grid.toRows)
private def box221_gram86_run8 : Option (Grid 12) := box221_gram86_run8Rows.map Grid.ofRows
private theorem box221_gram86_run8_eq : (box221_gram86_run0.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a4715491a38053a143)) = box221_gram86_run8 := by decide +kernel

private def box221_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram86_run8.bind (run (encodedSigns sides) 6 0x704370827341873140317130))).map Grid.toRows)
private def box221_gram86_run16 : Option (Grid 12) := box221_gram86_run16Rows.map Grid.ofRows
private theorem box221_gram86_run16_eq : (box221_gram86_run8.bind (run (encodedSigns sides) 6 0x704370827341873140317130)) = box221_gram86_run16 := by decide +kernel

private theorem box221_gram86_run : box221_gram85_left.bind (run (encodedSigns sides) 22 0x704370827341873140317130731043a6819573a4715491a38053a14370824351873175316431803150316310) = box221_gram86_run16 :=
  run_from_eq (encodedSigns sides) 8 14 0x704370827341873140317130731043a6819573a4715491a38053a14370824351873175316431803150316310 box221_gram86_run0_eq (run_from_eq (encodedSigns sides) 8 6 0x704370827341873140317130731043a6819573a4715491a38053a143 box221_gram86_run8_eq (box221_gram86_run16_eq))

def box221_gram86 : Tree 12 := .close 22 0x704370827341873140317130731043a6819573a4715491a38053a14370824351873175316431803150316310
private theorem box221_gram86_checked : box221_gram86.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram85_left = true :=
  Tree.checkToFrom_close_eq box221_gram86_run (by decide +kernel)

private def box221_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram85_right.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a4715491739153805370824351873175316431503173106310))).map Grid.toRows)
private def box221_gram87_run0 : Option (Grid 12) := box221_gram87_run0Rows.map Grid.ofRows
private theorem box221_gram87_run0_eq : (box221_gram85_right.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a4715491739153805370824351873175316431503173106310)) = box221_gram87_run0 := by decide +kernel

private def box221_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram87_run0.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a47154917391538053))).map Grid.toRows)
private def box221_gram87_run8 : Option (Grid 12) := box221_gram87_run8Rows.map Grid.ofRows
private theorem box221_gram87_run8_eq : (box221_gram87_run0.bind (run (encodedSigns sides) 8 0x704370827341873140317130731043a6819573a47154917391538053)) = box221_gram87_run8 := by decide +kernel

private def box221_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram87_run8.bind (run (encodedSigns sides) 6 0x704370827341873140317130))).map Grid.toRows)
private def box221_gram87_run16 : Option (Grid 12) := box221_gram87_run16Rows.map Grid.ofRows
private theorem box221_gram87_run16_eq : (box221_gram87_run8.bind (run (encodedSigns sides) 6 0x704370827341873140317130)) = box221_gram87_run16 := by decide +kernel

private theorem box221_gram87_run : box221_gram85_right.bind (run (encodedSigns sides) 22 0x704370827341873140317130731043a6819573a4715491739153805370824351873175316431503173106310) = box221_gram87_run16 :=
  run_from_eq (encodedSigns sides) 8 14 0x704370827341873140317130731043a6819573a4715491739153805370824351873175316431503173106310 box221_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 6 0x704370827341873140317130731043a6819573a47154917391538053 box221_gram87_run8_eq (box221_gram87_run16_eq))

def box221_gram87 : Tree 12 := .close 22 0x704370827341873140317130731043a6819573a4715491739153805370824351873175316431503173106310
private theorem box221_gram87_checked : box221_gram87.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram85_right = true :=
  Tree.checkToFrom_close_eq box221_gram87_run (by decide +kernel)

def box221_gram85 : Tree 12 := .split 49 0x43a6819573a463a47154917375316431731043a673a463a471547531643143a663a471547082873175316431759043a673a463a4a7936431731043a663a4643143a66381643143a68195915363816431739491839083a95398538153805343515031 1 3 (81267037211125) box221_gram86 box221_gram87
private theorem box221_gram85_checked : box221_gram85.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram81_right = true :=
  Tree.checkToFrom_split_eq box221_gram85_run box221_gram85_left_eq box221_gram85_right_eq box221_gram86_checked box221_gram87_checked

def box221_gram81 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81791464622074) box221_gram82 box221_gram85
private theorem box221_gram81_checked : box221_gram81.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram80_left = true :=
  Tree.checkToFrom_split_eq box221_gram81_run box221_gram81_left_eq box221_gram81_right_eq box221_gram82_checked box221_gram85_checked

private def box221_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram80_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box221_gram88_run0 : Option (Grid 12) := box221_gram88_run0Rows.map Grid.ofRows
private theorem box221_gram88_run0_eq : (box221_gram80_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box221_gram88_run0 := by decide +kernel

private def box221_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram88_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box221_gram88_run8 : Option (Grid 12) := box221_gram88_run8Rows.map Grid.ofRows
private theorem box221_gram88_run8_eq : (box221_gram88_run0.bind (run (encodedSigns sides) 1 0x6381)) = box221_gram88_run8 := by decide +kernel

private theorem box221_gram88_run : box221_gram80_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box221_gram88_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box221_gram88_run0_eq (box221_gram88_run8_eq)

private def box221_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram88_run8 0 0 3 5 (-81791464622074) false).map Grid.toRows)
private def box221_gram88_left : Option (Grid 12) := box221_gram88_leftRows.map Grid.ofRows
private theorem box221_gram88_left_eq : splitChild? (encodedSigns sides) box221_gram88_run8 0 0 3 5 (-81791464622074) false = box221_gram88_left := by decide +kernel

private def box221_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram88_run8 0 0 3 5 (-81791464622074) true).map Grid.toRows)
private def box221_gram88_right : Option (Grid 12) := box221_gram88_rightRows.map Grid.ofRows
private theorem box221_gram88_right_eq : splitChild? (encodedSigns sides) box221_gram88_run8 0 0 3 5 (-81791464622074) true = box221_gram88_right := by decide +kernel

private def box221_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram88_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box221_gram89_run0 : Option (Grid 12) := box221_gram89_run0Rows.map Grid.ofRows
private theorem box221_gram89_run0_eq : (box221_gram88_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531)) = box221_gram89_run0 := by decide +kernel

private def box221_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram89_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a893))).map Grid.toRows)
private def box221_gram89_run8 : Option (Grid 12) := box221_gram89_run8Rows.map Grid.ofRows
private theorem box221_gram89_run8_eq : (box221_gram89_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a893)) = box221_gram89_run8 := by decide +kernel

private def box221_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram89_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750))).map Grid.toRows)
private def box221_gram89_run16 : Option (Grid 12) := box221_gram89_run16Rows.map Grid.ofRows
private theorem box221_gram89_run16_eq : (box221_gram89_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750)) = box221_gram89_run16 := by decide +kernel

private theorem box221_gram89_run : box221_gram88_left.bind (run (encodedSigns sides) 24 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531) = box221_gram89_run16 :=
  run_from_eq (encodedSigns sides) 8 16 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531 box221_gram89_run0_eq (run_from_eq (encodedSigns sides) 8 8 0x731071547540409773a440317590a750945043a650616451a031403165a8a893 box221_gram89_run8_eq (box221_gram89_run16_eq))

private def box221_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram89_run16 0 0 1 3 (102482985716598) false).map Grid.toRows)
private def box221_gram89_left : Option (Grid 12) := box221_gram89_leftRows.map Grid.ofRows
private theorem box221_gram89_left_eq : splitChild? (encodedSigns sides) box221_gram89_run16 0 0 1 3 (102482985716598) false = box221_gram89_left := by decide +kernel

private def box221_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram89_run16 0 0 1 3 (102482985716598) true).map Grid.toRows)
private def box221_gram89_right : Option (Grid 12) := box221_gram89_rightRows.map Grid.ofRows
private theorem box221_gram89_right_eq : splitChild? (encodedSigns sides) box221_gram89_run16 0 0 1 3 (102482985716598) true = box221_gram89_right := by decide +kernel

private def box221_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram89_left.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a48163764370625061645143517631653140316310))).map Grid.toRows)
private def box221_gram90_run0 : Option (Grid 12) := box221_gram90_run0Rows.map Grid.ofRows
private theorem box221_gram90_run0_eq : (box221_gram89_left.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a48163764370625061645143517631653140316310)) = box221_gram90_run0 := by decide +kernel

private def box221_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram90_run0.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a481637643))).map Grid.toRows)
private def box221_gram90_run8 : Option (Grid 12) := box221_gram90_run8Rows.map Grid.ofRows
private theorem box221_gram90_run8_eq : (box221_gram90_run0.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a481637643)) = box221_gram90_run8 := by decide +kernel

private def box221_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram90_run8.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062506176316031759094507540731040977154658370626381))).map Grid.toRows)
private def box221_gram90_run16 : Option (Grid 12) := box221_gram90_run16Rows.map Grid.ofRows
private theorem box221_gram90_run16_eq : (box221_gram90_run8.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062506176316031759094507540731040977154658370626381)) = box221_gram90_run16 := by decide +kernel

private def box221_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram90_run16.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590))).map Grid.toRows)
private def box221_gram90_run24 : Option (Grid 12) := box221_gram90_run24Rows.map Grid.ofRows
private theorem box221_gram90_run24_eq : (box221_gram90_run16.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590)) = box221_gram90_run24 := by decide +kernel

private def box221_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram90_run24.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5))).map Grid.toRows)
private def box221_gram90_run32 : Option (Grid 12) := box221_gram90_run32Rows.map Grid.ofRows
private theorem box221_gram90_run32_eq : (box221_gram90_run24.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5)) = box221_gram90_run32 := by decide +kernel

private def box221_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram90_run32.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793))).map Grid.toRows)
private def box221_gram90_run40 : Option (Grid 12) := box221_gram90_run40Rows.map Grid.ofRows
private theorem box221_gram90_run40_eq : (box221_gram90_run32.bind (run (encodedSigns sides) 8 0x40a9a9b797a3a793a9539740731073a5a5747154a793)) = box221_gram90_run40 := by decide +kernel

private def box221_gram90_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram90_run40.bind (run (encodedSigns sides) 3 0x40a9a9b797a3))).map Grid.toRows)
private def box221_gram90_run48 : Option (Grid 12) := box221_gram90_run48Rows.map Grid.ofRows
private theorem box221_gram90_run48_eq : (box221_gram90_run40.bind (run (encodedSigns sides) 3 0x40a9a9b797a3)) = box221_gram90_run48 := by decide +kernel

private theorem box221_gram90_run : box221_gram89_left.bind (run (encodedSigns sides) 51 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a48163764370625061645143517631653140316310) = box221_gram90_run48 :=
  run_from_eq (encodedSigns sides) 8 43 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a48163764370625061645143517631653140316310 box221_gram90_run0_eq (run_from_eq (encodedSigns sides) 8 35 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a481637643 box221_gram90_run8_eq (run_from_eq (encodedSigns sides) 8 27 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062506176316031759094507540731040977154658370626381 box221_gram90_run16_eq (run_from_eq (encodedSigns sides) 8 19 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590 box221_gram90_run24_eq (run_from_eq (encodedSigns sides) 8 11 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5 box221_gram90_run32_eq (run_from_eq (encodedSigns sides) 8 3 0x40a9a9b797a3a793a9539740731073a5a5747154a793 box221_gram90_run40_eq (box221_gram90_run48_eq))))))

def box221_gram90 : Tree 12 := .close 51 0x40a9a9b797a3a793a9539740731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370625061763160317590945075407310409771546583706263817631403175909450754073a48163764370625061645143517631653140316310
private theorem box221_gram90_checked : box221_gram90.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram89_left = true :=
  Tree.checkToFrom_close_eq box221_gram90_run (by decide +kernel)

private def box221_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram89_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box221_gram91_run0 : Option (Grid 12) := box221_gram91_run0Rows.map Grid.ofRows
private theorem box221_gram91_run0_eq : (box221_gram89_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box221_gram91_run0 := by decide +kernel

private theorem box221_gram91_run : box221_gram89_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box221_gram91_run0 :=
  box221_gram91_run0_eq

def box221_gram91 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box221_gram91_checked : box221_gram91.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram89_right = true :=
  Tree.checkToFrom_close_eq box221_gram91_run (by decide +kernel)

def box221_gram89 : Tree 12 := .split 24 0x731071547540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531 1 3 (102482985716598) box221_gram90 box221_gram91
private theorem box221_gram89_checked : box221_gram89.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram88_left = true :=
  Tree.checkToFrom_split_eq box221_gram89_run box221_gram89_left_eq box221_gram89_right_eq box221_gram90_checked box221_gram91_checked

private def box221_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram88_right.bind (run (encodedSigns sides) 8 0x7590a75043a69083a0538053506164516583))).map Grid.toRows)
private def box221_gram92_run0 : Option (Grid 12) := box221_gram92_run0Rows.map Grid.ofRows
private theorem box221_gram92_run0_eq : (box221_gram88_right.bind (run (encodedSigns sides) 8 0x7590a75043a69083a0538053506164516583)) = box221_gram92_run0 := by decide +kernel

private def box221_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram92_run0.bind (run (encodedSigns sides) 1 0x7590))).map Grid.toRows)
private def box221_gram92_run8 : Option (Grid 12) := box221_gram92_run8Rows.map Grid.ofRows
private theorem box221_gram92_run8_eq : (box221_gram92_run0.bind (run (encodedSigns sides) 1 0x7590)) = box221_gram92_run8 := by decide +kernel

private theorem box221_gram92_run : box221_gram88_right.bind (run (encodedSigns sides) 9 0x7590a75043a69083a0538053506164516583) = box221_gram92_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x7590a75043a69083a0538053506164516583 box221_gram92_run0_eq (box221_gram92_run8_eq)

private def box221_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram92_run8 0 0 1 3 (102482985716598) false).map Grid.toRows)
private def box221_gram92_left : Option (Grid 12) := box221_gram92_leftRows.map Grid.ofRows
private theorem box221_gram92_left_eq : splitChild? (encodedSigns sides) box221_gram92_run8 0 0 1 3 (102482985716598) false = box221_gram92_left := by decide +kernel

private def box221_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box221_gram92_run8 0 0 1 3 (102482985716598) true).map Grid.toRows)
private def box221_gram92_right : Option (Grid 12) := box221_gram92_rightRows.map Grid.ofRows
private theorem box221_gram92_right_eq : splitChild? (encodedSigns sides) box221_gram92_run8 0 0 1 3 (102482985716598) true = box221_gram92_right := by decide +kernel

private def box221_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram92_left.bind (run (encodedSigns sides) 8 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053a143a043645143516531503140316310))).map Grid.toRows)
private def box221_gram93_run0 : Option (Grid 12) := box221_gram93_run0Rows.map Grid.ofRows
private theorem box221_gram93_run0_eq : (box221_gram92_left.bind (run (encodedSigns sides) 8 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053a143a043645143516531503140316310)) = box221_gram93_run0 := by decide +kernel

private def box221_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram93_run0.bind (run (encodedSigns sides) 8 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053))).map Grid.toRows)
private def box221_gram93_run8 : Option (Grid 12) := box221_gram93_run8Rows.map Grid.ofRows
private theorem box221_gram93_run8_eq : (box221_gram93_run0.bind (run (encodedSigns sides) 8 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053)) = box221_gram93_run8 := by decide +kernel

private def box221_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram93_run8.bind (run (encodedSigns sides) 8 0x74a3a79373417130731043a673a471a4a163a9537082638187316431))).map Grid.toRows)
private def box221_gram93_run16 : Option (Grid 12) := box221_gram93_run16Rows.map Grid.ofRows
private theorem box221_gram93_run16_eq : (box221_gram93_run8.bind (run (encodedSigns sides) 8 0x74a3a79373417130731043a673a471a4a163a9537082638187316431)) = box221_gram93_run16 := by decide +kernel

private def box221_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram93_run16.bind (run (encodedSigns sides) 6 0x74a3a79373417130731043a6))).map Grid.toRows)
private def box221_gram93_run24 : Option (Grid 12) := box221_gram93_run24Rows.map Grid.ofRows
private theorem box221_gram93_run24_eq : (box221_gram93_run16.bind (run (encodedSigns sides) 6 0x74a3a79373417130731043a6)) = box221_gram93_run24 := by decide +kernel

private theorem box221_gram93_run : box221_gram92_left.bind (run (encodedSigns sides) 30 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053a143a043645143516531503140316310) = box221_gram93_run24 :=
  run_from_eq (encodedSigns sides) 8 22 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053a143a043645143516531503140316310 box221_gram93_run0_eq (run_from_eq (encodedSigns sides) 8 14 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053 box221_gram93_run8_eq (run_from_eq (encodedSigns sides) 8 6 0x74a3a79373417130731043a673a471a4a163a9537082638187316431 box221_gram93_run16_eq (box221_gram93_run24_eq)))

def box221_gram93 : Tree 12 := .close 30 0x74a3a79373417130731043a673a471a4a163a9537082638187316431a7507540731043a673a4a56481538053a143a043645143516531503140316310
private theorem box221_gram93_checked : box221_gram93.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram92_left = true :=
  Tree.checkToFrom_close_eq box221_gram93_run (by decide +kernel)

private def box221_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box221_gram92_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310))).map Grid.toRows)
private def box221_gram94_run0 : Option (Grid 12) := box221_gram94_run0Rows.map Grid.ofRows
private theorem box221_gram94_run0_eq : (box221_gram92_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310)) = box221_gram94_run0 := by decide +kernel

private theorem box221_gram94_run : box221_gram92_right.bind (run (encodedSigns sides) 7 0x3210328621868163638186316310) = box221_gram94_run0 :=
  box221_gram94_run0_eq

def box221_gram94 : Tree 12 := .close 7 0x3210328621868163638186316310
private theorem box221_gram94_checked : box221_gram94.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram92_right = true :=
  Tree.checkToFrom_close_eq box221_gram94_run (by decide +kernel)

def box221_gram92 : Tree 12 := .split 9 0x7590a75043a69083a0538053506164516583 1 3 (102482985716598) box221_gram93 box221_gram94
private theorem box221_gram92_checked : box221_gram92.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram88_right = true :=
  Tree.checkToFrom_split_eq box221_gram92_run box221_gram92_left_eq box221_gram92_right_eq box221_gram93_checked box221_gram94_checked

def box221_gram88 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81791464622074) box221_gram89 box221_gram92
private theorem box221_gram88_checked : box221_gram88.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram80_right = true :=
  Tree.checkToFrom_split_eq box221_gram88_run box221_gram88_left_eq box221_gram88_right_eq box221_gram89_checked box221_gram92_checked

def box221_gram80 : Tree 12 := .split 1 0x9853 1 3 (91875011463862) box221_gram81 box221_gram88
theorem box221_gram80_checked : box221_gram80.checkToFrom (encodedSigns sides) (finish box221Bounds) box221_gram70_right = true :=
  Tree.checkToFrom_split_eq box221_gram80_run box221_gram80_left_eq box221_gram80_right_eq box221_gram81_checked box221_gram88_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
