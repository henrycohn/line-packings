module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box219.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box219.Bounds

/-! # Motion replay on coherence interval 219
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box219_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram68_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box219_gram78_run0 : Option (Grid 12) := box219_gram78_run0Rows.map Grid.ofRows
private theorem box219_gram78_run0_eq : (box219_gram68_right.bind (run (encodedSigns sides) 1 0x9853)) = box219_gram78_run0 := by decide +kernel

private theorem box219_gram78_run : box219_gram68_right.bind (run (encodedSigns sides) 1 0x9853) = box219_gram78_run0 :=
  box219_gram78_run0_eq

private def box219_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram78_run0 0 0 1 3 (91834137318189) false).map Grid.toRows)
private def box219_gram78_left : Option (Grid 12) := box219_gram78_leftRows.map Grid.ofRows
private theorem box219_gram78_left_eq : splitChild? (encodedSigns sides) box219_gram78_run0 0 0 1 3 (91834137318189) false = box219_gram78_left := by decide +kernel

private def box219_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram78_run0 0 0 1 3 (91834137318189) true).map Grid.toRows)
private def box219_gram78_right : Option (Grid 12) := box219_gram78_rightRows.map Grid.ofRows
private theorem box219_gram78_right_eq : splitChild? (encodedSigns sides) box219_gram78_run0 0 0 1 3 (91834137318189) true = box219_gram78_right := by decide +kernel

private def box219_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box219_gram79_run0 : Option (Grid 12) := box219_gram79_run0Rows.map Grid.ofRows
private theorem box219_gram79_run0_eq : (box219_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box219_gram79_run0 := by decide +kernel

private theorem box219_gram79_run : box219_gram78_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box219_gram79_run0 :=
  box219_gram79_run0_eq

private def box219_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram79_run0 0 0 3 5 (-81772808031253) false).map Grid.toRows)
private def box219_gram79_left : Option (Grid 12) := box219_gram79_leftRows.map Grid.ofRows
private theorem box219_gram79_left_eq : splitChild? (encodedSigns sides) box219_gram79_run0 0 0 3 5 (-81772808031253) false = box219_gram79_left := by decide +kernel

private def box219_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram79_run0 0 0 3 5 (-81772808031253) true).map Grid.toRows)
private def box219_gram79_right : Option (Grid 12) := box219_gram79_rightRows.map Grid.ofRows
private theorem box219_gram79_right_eq : splitChild? (encodedSigns sides) box219_gram79_run0 0 0 3 5 (-81772808031253) true = box219_gram79_right := by decide +kernel

private def box219_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031))).map Grid.toRows)
private def box219_gram80_run0 : Option (Grid 12) := box219_gram80_run0Rows.map Grid.ofRows
private theorem box219_gram80_run0_eq : (box219_gram79_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031)) = box219_gram80_run0 := by decide +kernel

private def box219_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram80_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a75081959153))).map Grid.toRows)
private def box219_gram80_run8 : Option (Grid 12) := box219_gram80_run8Rows.map Grid.ofRows
private theorem box219_gram80_run8_eq : (box219_gram80_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a75081959153)) = box219_gram80_run8 := by decide +kernel

private def box219_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram80_run8.bind (run (encodedSigns sides) 2 0x43a66431))).map Grid.toRows)
private def box219_gram80_run16 : Option (Grid 12) := box219_gram80_run16Rows.map Grid.ofRows
private theorem box219_gram80_run16_eq : (box219_gram80_run8.bind (run (encodedSigns sides) 2 0x43a66431)) = box219_gram80_run16 := by decide +kernel

private theorem box219_gram80_run : box219_gram79_left.bind (run (encodedSigns sides) 18 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031) = box219_gram80_run16 :=
  run_from_eq (encodedSigns sides) 8 10 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031 box219_gram80_run0_eq (run_from_eq (encodedSigns sides) 8 2 0x43a6643143a6643143a663816431a75081959153 box219_gram80_run8_eq (box219_gram80_run16_eq))

private def box219_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram80_run16 0 0 1 3 (81210664171525) false).map Grid.toRows)
private def box219_gram80_left : Option (Grid 12) := box219_gram80_leftRows.map Grid.ofRows
private theorem box219_gram80_left_eq : splitChild? (encodedSigns sides) box219_gram80_run16 0 0 1 3 (81210664171525) false = box219_gram80_left := by decide +kernel

private def box219_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram80_run16 0 0 1 3 (81210664171525) true).map Grid.toRows)
private def box219_gram80_right : Option (Grid 12) := box219_gram80_rightRows.map Grid.ofRows
private theorem box219_gram80_right_eq : splitChild? (encodedSigns sides) box219_gram80_run16 0 0 1 3 (81210664171525) true = box219_gram80_right := by decide +kernel

private def box219_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram80_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310))).map Grid.toRows)
private def box219_gram81_run0 : Option (Grid 12) := box219_gram81_run0Rows.map Grid.ofRows
private theorem box219_gram81_run0_eq : (box219_gram80_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310)) = box219_gram81_run0 := by decide +kernel

private def box219_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram81_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a4))).map Grid.toRows)
private def box219_gram81_run8 : Option (Grid 12) := box219_gram81_run8Rows.map Grid.ofRows
private theorem box219_gram81_run8_eq : (box219_gram81_run0.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a4)) = box219_gram81_run8 := by decide +kernel

private def box219_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram81_run8.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082))).map Grid.toRows)
private def box219_gram81_run16 : Option (Grid 12) := box219_gram81_run16Rows.map Grid.ofRows
private theorem box219_gram81_run16_eq : (box219_gram81_run8.bind (run (encodedSigns sides) 8 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082)) = box219_gram81_run16 := by decide +kernel

private def box219_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram81_run16.bind (run (encodedSigns sides) 8 0x73417130731043a673a47154708287317531))).map Grid.toRows)
private def box219_gram81_run24 : Option (Grid 12) := box219_gram81_run24Rows.map Grid.ofRows
private theorem box219_gram81_run24_eq : (box219_gram81_run16.bind (run (encodedSigns sides) 8 0x73417130731043a673a47154708287317531)) = box219_gram81_run24 := by decide +kernel

private def box219_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram81_run24.bind (run (encodedSigns sides) 1 0x7341))).map Grid.toRows)
private def box219_gram81_run32 : Option (Grid 12) := box219_gram81_run32Rows.map Grid.ofRows
private theorem box219_gram81_run32_eq : (box219_gram81_run24.bind (run (encodedSigns sides) 1 0x7341)) = box219_gram81_run32 := by decide +kernel

private theorem box219_gram81_run : box219_gram80_left.bind (run (encodedSigns sides) 33 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310) = box219_gram81_run32 :=
  run_from_eq (encodedSigns sides) 8 25 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310 box219_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 17 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a4 box219_gram81_run8_eq (run_from_eq (encodedSigns sides) 8 9 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082 box219_gram81_run16_eq (run_from_eq (encodedSigns sides) 8 1 0x73417130731043a673a47154708287317531 box219_gram81_run24_eq (box219_gram81_run32_eq))))

def box219_gram81 : Tree 12 := .close 33 0x73417130731043a673a4715470828731753164317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310
private theorem box219_gram81_checked : box219_gram81.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram80_left = true :=
  Tree.checkToFrom_close_eq box219_gram81_run (by decide +kernel)

private def box219_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram80_right.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a690838153805363814351643150316310))).map Grid.toRows)
private def box219_gram82_run0 : Option (Grid 12) := box219_gram82_run0Rows.map Grid.ofRows
private theorem box219_gram82_run0_eq : (box219_gram80_right.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a690838153805363814351643150316310)) = box219_gram82_run0 := by decide +kernel

private def box219_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram82_run0.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a6))).map Grid.toRows)
private def box219_gram82_run8 : Option (Grid 12) := box219_gram82_run8Rows.map Grid.ofRows
private theorem box219_gram82_run8_eq : (box219_gram82_run0.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a6)) = box219_gram82_run8 := by decide +kernel

private def box219_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram82_run8.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731))).map Grid.toRows)
private def box219_gram82_run16 : Option (Grid 12) := box219_gram82_run16Rows.map Grid.ofRows
private theorem box219_gram82_run16_eq : (box219_gram82_run8.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731)) = box219_gram82_run16 := by decide +kernel

private def box219_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram82_run16.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a73187314031))).map Grid.toRows)
private def box219_gram82_run24 : Option (Grid 12) := box219_gram82_run24Rows.map Grid.ofRows
private theorem box219_gram82_run24_eq : (box219_gram82_run16.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a73187314031)) = box219_gram82_run24 := by decide +kernel

private def box219_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram82_run24.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a9537082))).map Grid.toRows)
private def box219_gram82_run32 : Option (Grid 12) := box219_gram82_run32Rows.map Grid.ofRows
private theorem box219_gram82_run32_eq : (box219_gram82_run24.bind (run (encodedSigns sides) 8 0x74a3a79373107154a953708275907540a574a7938793a9537082)) = box219_gram82_run32 := by decide +kernel

private def box219_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram82_run32.bind (run (encodedSigns sides) 5 0x74a3a79373107154a953))).map Grid.toRows)
private def box219_gram82_run40 : Option (Grid 12) := box219_gram82_run40Rows.map Grid.ofRows
private theorem box219_gram82_run40_eq : (box219_gram82_run32.bind (run (encodedSigns sides) 5 0x74a3a79373107154a953)) = box219_gram82_run40 := by decide +kernel

private theorem box219_gram82_run : box219_gram80_right.bind (run (encodedSigns sides) 45 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a690838153805363814351643150316310) = box219_gram82_run40 :=
  run_from_eq (encodedSigns sides) 8 37 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a690838153805363814351643150316310 box219_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 29 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a6 box219_gram82_run8_eq (run_from_eq (encodedSigns sides) 8 21 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731 box219_gram82_run16_eq (run_from_eq (encodedSigns sides) 8 13 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a73187314031 box219_gram82_run24_eq (run_from_eq (encodedSigns sides) 8 5 0x74a3a79373107154a953708275907540a574a7938793a9537082 box219_gram82_run32_eq (box219_gram82_run40_eq)))))

def box219_gram82 : Tree 12 := .close 45 0x74a3a79373107154a953708275907540a574a7938793a95370828731731073a471547082a7318731403175907540731043a673a4715470828731643140317590731043a673a4643143a690838153805363814351643150316310
private theorem box219_gram82_checked : box219_gram82.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram80_right = true :=
  Tree.checkToFrom_close_eq box219_gram82_run (by decide +kernel)

def box219_gram80 : Tree 12 := .split 18 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031 1 3 (81210664171525) box219_gram81 box219_gram82
private theorem box219_gram80_checked : box219_gram80.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram79_left = true :=
  Tree.checkToFrom_split_eq box219_gram80_run box219_gram80_left_eq box219_gram80_right_eq box219_gram81_checked box219_gram82_checked

private def box219_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram79_right.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a794739491839083a95398538153a053805343515031))).map Grid.toRows)
private def box219_gram83_run0 : Option (Grid 12) := box219_gram83_run0Rows.map Grid.ofRows
private theorem box219_gram83_run0_eq : (box219_gram79_right.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a794739491839083a95398538153a053805343515031)) = box219_gram83_run0 := by decide +kernel

private def box219_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a79473949183))).map Grid.toRows)
private def box219_gram83_run8 : Option (Grid 12) := box219_gram83_run8Rows.map Grid.ofRows
private theorem box219_gram83_run8_eq : (box219_gram83_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a79473949183)) = box219_gram83_run8 := by decide +kernel

private def box219_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_run8.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381))).map Grid.toRows)
private def box219_gram83_run16 : Option (Grid 12) := box219_gram83_run16Rows.map Grid.ofRows
private theorem box219_gram83_run16_eq : (box219_gram83_run8.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381)) = box219_gram83_run16 := by decide +kernel

private def box219_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_run16.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6))).map Grid.toRows)
private def box219_gram83_run24 : Option (Grid 12) := box219_gram83_run24Rows.map Grid.ofRows
private theorem box219_gram83_run24_eq : (box219_gram83_run16.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6)) = box219_gram83_run24 := by decide +kernel

private def box219_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_run24.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a4715487937082))).map Grid.toRows)
private def box219_gram83_run32 : Option (Grid 12) := box219_gram83_run32Rows.map Grid.ofRows
private theorem box219_gram83_run32_eq : (box219_gram83_run24.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a47154917375316431731043a673a463a4715487937082)) = box219_gram83_run32 := by decide +kernel

private def box219_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_run32.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a4715491737531))).map Grid.toRows)
private def box219_gram83_run40 : Option (Grid 12) := box219_gram83_run40Rows.map Grid.ofRows
private theorem box219_gram83_run40_eq : (box219_gram83_run32.bind (run (encodedSigns sides) 8 0x43a6643143a6819573a463a4715491737531)) = box219_gram83_run40 := by decide +kernel

private def box219_gram83_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_run40.bind (run (encodedSigns sides) 1 0x43a6))).map Grid.toRows)
private def box219_gram83_run48 : Option (Grid 12) := box219_gram83_run48Rows.map Grid.ofRows
private theorem box219_gram83_run48_eq : (box219_gram83_run40.bind (run (encodedSigns sides) 1 0x43a6)) = box219_gram83_run48 := by decide +kernel

private theorem box219_gram83_run : box219_gram79_right.bind (run (encodedSigns sides) 49 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a794739491839083a95398538153a053805343515031) = box219_gram83_run48 :=
  run_from_eq (encodedSigns sides) 8 41 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a794739491839083a95398538153a053805343515031 box219_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 33 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a79473949183 box219_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 25 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381 box219_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 17 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6 box219_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 9 0x43a6643143a6819573a463a47154917375316431731043a673a463a4715487937082 box219_gram83_run32_eq (run_from_eq (encodedSigns sides) 8 1 0x43a6643143a6819573a463a4715491737531 box219_gram83_run40_eq (box219_gram83_run48_eq))))))

private def box219_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram83_run48 0 0 1 3 (81210664171525) false).map Grid.toRows)
private def box219_gram83_left : Option (Grid 12) := box219_gram83_leftRows.map Grid.ofRows
private theorem box219_gram83_left_eq : splitChild? (encodedSigns sides) box219_gram83_run48 0 0 1 3 (81210664171525) false = box219_gram83_left := by decide +kernel

private def box219_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram83_run48 0 0 1 3 (81210664171525) true).map Grid.toRows)
private def box219_gram83_right : Option (Grid 12) := box219_gram83_rightRows.map Grid.ofRows
private theorem box219_gram83_right_eq : splitChild? (encodedSigns sides) box219_gram83_run48 0 0 1 3 (81210664171525) true = box219_gram83_right := by decide +kernel

private def box219_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a471547082435187317531643180316310))).map Grid.toRows)
private def box219_gram84_run0 : Option (Grid 12) := box219_gram84_run0Rows.map Grid.ofRows
private theorem box219_gram84_run0_eq : (box219_gram83_left.bind (run (encodedSigns sides) 8 0x73417130731043a673a471547082435187317531643180316310)) = box219_gram84_run0 := by decide +kernel

private def box219_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram84_run0.bind (run (encodedSigns sides) 5 0x73417130731043a673a4))).map Grid.toRows)
private def box219_gram84_run8 : Option (Grid 12) := box219_gram84_run8Rows.map Grid.ofRows
private theorem box219_gram84_run8_eq : (box219_gram84_run0.bind (run (encodedSigns sides) 5 0x73417130731043a673a4)) = box219_gram84_run8 := by decide +kernel

private theorem box219_gram84_run : box219_gram83_left.bind (run (encodedSigns sides) 13 0x73417130731043a673a471547082435187317531643180316310) = box219_gram84_run8 :=
  run_from_eq (encodedSigns sides) 8 5 0x73417130731043a673a471547082435187317531643180316310 box219_gram84_run0_eq (box219_gram84_run8_eq)

def box219_gram84 : Tree 12 := .close 13 0x73417130731043a673a471547082435187317531643180316310
private theorem box219_gram84_checked : box219_gram84.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram83_left = true :=
  Tree.checkToFrom_close_eq box219_gram84_run (by decide +kernel)

private def box219_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram83_right.bind (run (encodedSigns sides) 8 0x73417130731043a673a470824351873164316310))).map Grid.toRows)
private def box219_gram85_run0 : Option (Grid 12) := box219_gram85_run0Rows.map Grid.ofRows
private theorem box219_gram85_run0_eq : (box219_gram83_right.bind (run (encodedSigns sides) 8 0x73417130731043a673a470824351873164316310)) = box219_gram85_run0 := by decide +kernel

private def box219_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram85_run0.bind (run (encodedSigns sides) 2 0x73417130))).map Grid.toRows)
private def box219_gram85_run8 : Option (Grid 12) := box219_gram85_run8Rows.map Grid.ofRows
private theorem box219_gram85_run8_eq : (box219_gram85_run0.bind (run (encodedSigns sides) 2 0x73417130)) = box219_gram85_run8 := by decide +kernel

private theorem box219_gram85_run : box219_gram83_right.bind (run (encodedSigns sides) 10 0x73417130731043a673a470824351873164316310) = box219_gram85_run8 :=
  run_from_eq (encodedSigns sides) 8 2 0x73417130731043a673a470824351873164316310 box219_gram85_run0_eq (box219_gram85_run8_eq)

def box219_gram85 : Tree 12 := .close 10 0x73417130731043a673a470824351873164316310
private theorem box219_gram85_checked : box219_gram85.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram83_right = true :=
  Tree.checkToFrom_close_eq box219_gram85_run (by decide +kernel)

def box219_gram83 : Tree 12 := .split 49 0x43a6643143a6819573a463a47154917375316431731043a673a463a47154879370827531643143a673a463a48731643143a6819573a463a4643143a6715491536381753164317590a75073a4a794739491839083a95398538153a053805343515031 1 3 (81210664171525) box219_gram84 box219_gram85
private theorem box219_gram83_checked : box219_gram83.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram79_right = true :=
  Tree.checkToFrom_split_eq box219_gram83_run box219_gram83_left_eq box219_gram83_right_eq box219_gram84_checked box219_gram85_checked

def box219_gram79 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81772808031253) box219_gram80 box219_gram83
private theorem box219_gram79_checked : box219_gram79.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram78_left = true :=
  Tree.checkToFrom_split_eq box219_gram79_run box219_gram79_left_eq box219_gram79_right_eq box219_gram80_checked box219_gram83_checked

private def box219_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box219_gram86_run0 : Option (Grid 12) := box219_gram86_run0Rows.map Grid.ofRows
private theorem box219_gram86_run0_eq : (box219_gram78_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box219_gram86_run0 := by decide +kernel

private def box219_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram86_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box219_gram86_run8 : Option (Grid 12) := box219_gram86_run8Rows.map Grid.ofRows
private theorem box219_gram86_run8_eq : (box219_gram86_run0.bind (run (encodedSigns sides) 1 0x6381)) = box219_gram86_run8 := by decide +kernel

private theorem box219_gram86_run : box219_gram78_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box219_gram86_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box219_gram86_run0_eq (box219_gram86_run8_eq)

private def box219_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram86_run8 0 0 3 5 (-81772808031253) false).map Grid.toRows)
private def box219_gram86_left : Option (Grid 12) := box219_gram86_leftRows.map Grid.ofRows
private theorem box219_gram86_left_eq : splitChild? (encodedSigns sides) box219_gram86_run8 0 0 3 5 (-81772808031253) false = box219_gram86_left := by decide +kernel

private def box219_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram86_run8 0 0 3 5 (-81772808031253) true).map Grid.toRows)
private def box219_gram86_right : Option (Grid 12) := box219_gram86_rightRows.map Grid.ofRows
private theorem box219_gram86_right_eq : splitChild? (encodedSigns sides) box219_gram86_run8 0 0 3 5 (-81772808031253) true = box219_gram86_right := by decide +kernel

private def box219_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram86_left.bind (run (encodedSigns sides) 8 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box219_gram87_run0 : Option (Grid 12) := box219_gram87_run0Rows.map Grid.ofRows
private theorem box219_gram87_run0_eq : (box219_gram86_left.bind (run (encodedSigns sides) 8 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531)) = box219_gram87_run0 := by decide +kernel

private def box219_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram87_run0.bind (run (encodedSigns sides) 8 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a893))).map Grid.toRows)
private def box219_gram87_run8 : Option (Grid 12) := box219_gram87_run8Rows.map Grid.ofRows
private theorem box219_gram87_run8_eq : (box219_gram87_run0.bind (run (encodedSigns sides) 8 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a893)) = box219_gram87_run8 := by decide +kernel

private def box219_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram87_run8.bind (run (encodedSigns sides) 8 0x7154754073104097715494507540409773a440317590a750))).map Grid.toRows)
private def box219_gram87_run16 : Option (Grid 12) := box219_gram87_run16Rows.map Grid.ofRows
private theorem box219_gram87_run16_eq : (box219_gram87_run8.bind (run (encodedSigns sides) 8 0x7154754073104097715494507540409773a440317590a750)) = box219_gram87_run16 := by decide +kernel

private def box219_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram87_run16.bind (run (encodedSigns sides) 4 0x7154754073104097))).map Grid.toRows)
private def box219_gram87_run24 : Option (Grid 12) := box219_gram87_run24Rows.map Grid.ofRows
private theorem box219_gram87_run24_eq : (box219_gram87_run16.bind (run (encodedSigns sides) 4 0x7154754073104097)) = box219_gram87_run24 := by decide +kernel

private theorem box219_gram87_run : box219_gram86_left.bind (run (encodedSigns sides) 28 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531) = box219_gram87_run24 :=
  run_from_eq (encodedSigns sides) 8 20 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531 box219_gram87_run0_eq (run_from_eq (encodedSigns sides) 8 12 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a893 box219_gram87_run8_eq (run_from_eq (encodedSigns sides) 8 4 0x7154754073104097715494507540409773a440317590a750 box219_gram87_run16_eq (box219_gram87_run24_eq)))

private def box219_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram87_run24 0 0 1 3 (102457610464852) false).map Grid.toRows)
private def box219_gram87_left : Option (Grid 12) := box219_gram87_leftRows.map Grid.ofRows
private theorem box219_gram87_left_eq : splitChild? (encodedSigns sides) box219_gram87_run24 0 0 1 3 (102457610464852) false = box219_gram87_left := by decide +kernel

private def box219_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram87_run24 0 0 1 3 (102457610464852) true).map Grid.toRows)
private def box219_gram87_right : Option (Grid 12) := box219_gram87_rightRows.map Grid.ofRows
private theorem box219_gram87_right_eq : splitChild? (encodedSigns sides) box219_gram87_run24 0 0 1 3 (102457610464852) true = box219_gram87_right := by decide +kernel

private def box219_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram87_left.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a4658381637062506164514351863176316531603140316310))).map Grid.toRows)
private def box219_gram88_run0 : Option (Grid 12) := box219_gram88_run0Rows.map Grid.ofRows
private theorem box219_gram88_run0_eq : (box219_gram87_left.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a4658381637062506164514351863176316531603140316310)) = box219_gram88_run0 := by decide +kernel

private def box219_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a46583816370625061))).map Grid.toRows)
private def box219_gram88_run8 : Option (Grid 12) := box219_gram88_run8Rows.map Grid.ofRows
private theorem box219_gram88_run8_eq : (box219_gram88_run0.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a46583816370625061)) = box219_gram88_run8 := by decide +kernel

private def box219_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310))).map Grid.toRows)
private def box219_gram88_run16 : Option (Grid 12) := box219_gram88_run16Rows.map Grid.ofRows
private theorem box219_gram88_run16_eq : (box219_gram88_run8.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310)) = box219_gram88_run16 := by decide +kernel

private def box219_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381))).map Grid.toRows)
private def box219_gram88_run24 : Option (Grid 12) := box219_gram88_run24Rows.map Grid.ofRows
private theorem box219_gram88_run24_eq : (box219_gram88_run16.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381)) = box219_gram88_run24 := by decide +kernel

private def box219_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370627631403175909450))).map Grid.toRows)
private def box219_gram88_run32 : Option (Grid 12) := box219_gram88_run32Rows.map Grid.ofRows
private theorem box219_gram88_run32_eq : (box219_gram88_run24.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370627631403175909450)) = box219_gram88_run32 := by decide +kernel

private def box219_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run32.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5))).map Grid.toRows)
private def box219_gram88_run40 : Option (Grid 12) := box219_gram88_run40Rows.map Grid.ofRows
private theorem box219_gram88_run40_eq : (box219_gram88_run32.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5)) = box219_gram88_run40 := by decide +kernel

private def box219_gram88_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run40.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793))).map Grid.toRows)
private def box219_gram88_run48 : Option (Grid 12) := box219_gram88_run48Rows.map Grid.ofRows
private theorem box219_gram88_run48_eq : (box219_gram88_run40.bind (run (encodedSigns sides) 8 0xa154a593a973a9539753731073a5a5747154a793)) = box219_gram88_run48 := by decide +kernel

private def box219_gram88_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram88_run48.bind (run (encodedSigns sides) 2 0xa154a593))).map Grid.toRows)
private def box219_gram88_run56 : Option (Grid 12) := box219_gram88_run56Rows.map Grid.ofRows
private theorem box219_gram88_run56_eq : (box219_gram88_run48.bind (run (encodedSigns sides) 2 0xa154a593)) = box219_gram88_run56 := by decide +kernel

private theorem box219_gram88_run : box219_gram87_left.bind (run (encodedSigns sides) 58 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a4658381637062506164514351863176316531603140316310) = box219_gram88_run56 :=
  run_from_eq (encodedSigns sides) 8 50 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a4658381637062506164514351863176316531603140316310 box219_gram88_run0_eq (run_from_eq (encodedSigns sides) 8 42 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a46583816370625061 box219_gram88_run8_eq (run_from_eq (encodedSigns sides) 8 34 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310 box219_gram88_run16_eq (run_from_eq (encodedSigns sides) 8 26 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a4715470626381 box219_gram88_run24_eq (run_from_eq (encodedSigns sides) 8 18 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370627631403175909450 box219_gram88_run32_eq (run_from_eq (encodedSigns sides) 8 10 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5 box219_gram88_run40_eq (run_from_eq (encodedSigns sides) 8 2 0xa154a593a973a9539753731073a5a5747154a793 box219_gram88_run48_eq (box219_gram88_run56_eq)))))))

def box219_gram88 : Tree 12 := .close 58 0xa154a593a973a9539753731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763140317590945075407310409743a673a471547062638150616451763140317590945075407310409743a6a18673a4658381637062506164514351863176316531603140316310
private theorem box219_gram88_checked : box219_gram88.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram87_left = true :=
  Tree.checkToFrom_close_eq box219_gram88_run (by decide +kernel)

private def box219_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box219_gram89_run0 : Option (Grid 12) := box219_gram89_run0Rows.map Grid.ofRows
private theorem box219_gram89_run0_eq : (box219_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box219_gram89_run0 := by decide +kernel

private theorem box219_gram89_run : box219_gram87_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box219_gram89_run0 :=
  box219_gram89_run0_eq

def box219_gram89 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box219_gram89_checked : box219_gram89.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram87_right = true :=
  Tree.checkToFrom_close_eq box219_gram89_run (by decide +kernel)

def box219_gram87 : Tree 12 := .split 28 0x7154754073104097715494507540409773a440317590a750945043a650616451a031403165a8a8939083a9539853a1538053506143516531 1 3 (102457610464852) box219_gram88 box219_gram89
private theorem box219_gram87_checked : box219_gram87.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram86_left = true :=
  Tree.checkToFrom_split_eq box219_gram87_run box219_gram87_left_eq box219_gram87_right_eq box219_gram88_checked box219_gram89_checked

private def box219_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583))).map Grid.toRows)
private def box219_gram90_run0 : Option (Grid 12) := box219_gram90_run0Rows.map Grid.ofRows
private theorem box219_gram90_run0_eq : (box219_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583)) = box219_gram90_run0 := by decide +kernel

private theorem box219_gram90_run : box219_gram86_right.bind (run (encodedSigns sides) 6 0xa75043a6a053506164516583) = box219_gram90_run0 :=
  box219_gram90_run0_eq

private def box219_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram90_run0 0 0 1 3 (102457610464852) false).map Grid.toRows)
private def box219_gram90_left : Option (Grid 12) := box219_gram90_leftRows.map Grid.ofRows
private theorem box219_gram90_left_eq : splitChild? (encodedSigns sides) box219_gram90_run0 0 0 1 3 (102457610464852) false = box219_gram90_left := by decide +kernel

private def box219_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box219_gram90_run0 0 0 1 3 (102457610464852) true).map Grid.toRows)
private def box219_gram90_right : Option (Grid 12) := box219_gram90_rightRows.map Grid.ofRows
private theorem box219_gram90_right_eq : splitChild? (encodedSigns sides) box219_gram90_run0 0 0 1 3 (102457610464852) true = box219_gram90_right := by decide +kernel

private def box219_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a7507350754043a673a4a16381538053a043645143516531503140316310))).map Grid.toRows)
private def box219_gram91_run0 : Option (Grid 12) := box219_gram91_run0Rows.map Grid.ofRows
private theorem box219_gram91_run0_eq : (box219_gram90_left.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a7507350754043a673a4a16381538053a043645143516531503140316310)) = box219_gram91_run0 := by decide +kernel

private def box219_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a7507350754043a673a4a1638153))).map Grid.toRows)
private def box219_gram91_run8 : Option (Grid 12) := box219_gram91_run8Rows.map Grid.ofRows
private theorem box219_gram91_run8_eq : (box219_gram91_run0.bind (run (encodedSigns sides) 8 0x73417130731073a471a470828731a7507350754043a673a4a1638153)) = box219_gram91_run8 := by decide +kernel

private def box219_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram91_run8.bind (run (encodedSigns sides) 6 0x73417130731073a471a47082))).map Grid.toRows)
private def box219_gram91_run16 : Option (Grid 12) := box219_gram91_run16Rows.map Grid.ofRows
private theorem box219_gram91_run16_eq : (box219_gram91_run8.bind (run (encodedSigns sides) 6 0x73417130731073a471a47082)) = box219_gram91_run16 := by decide +kernel

private theorem box219_gram91_run : box219_gram90_left.bind (run (encodedSigns sides) 22 0x73417130731073a471a470828731a7507350754043a673a4a16381538053a043645143516531503140316310) = box219_gram91_run16 :=
  run_from_eq (encodedSigns sides) 8 14 0x73417130731073a471a470828731a7507350754043a673a4a16381538053a043645143516531503140316310 box219_gram91_run0_eq (run_from_eq (encodedSigns sides) 8 6 0x73417130731073a471a470828731a7507350754043a673a4a1638153 box219_gram91_run8_eq (box219_gram91_run16_eq))

def box219_gram91 : Tree 12 := .close 22 0x73417130731073a471a470828731a7507350754043a673a4a16381538053a043645143516531503140316310
private theorem box219_gram91_checked : box219_gram91.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram90_left = true :=
  Tree.checkToFrom_close_eq box219_gram91_run (by decide +kernel)

private def box219_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box219_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box219_gram92_run0 : Option (Grid 12) := box219_gram92_run0Rows.map Grid.ofRows
private theorem box219_gram92_run0_eq : (box219_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box219_gram92_run0 := by decide +kernel

private theorem box219_gram92_run : box219_gram90_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box219_gram92_run0 :=
  box219_gram92_run0_eq

def box219_gram92 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box219_gram92_checked : box219_gram92.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram90_right = true :=
  Tree.checkToFrom_close_eq box219_gram92_run (by decide +kernel)

def box219_gram90 : Tree 12 := .split 6 0xa75043a6a053506164516583 1 3 (102457610464852) box219_gram91 box219_gram92
private theorem box219_gram90_checked : box219_gram90.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram86_right = true :=
  Tree.checkToFrom_split_eq box219_gram90_run box219_gram90_left_eq box219_gram90_right_eq box219_gram91_checked box219_gram92_checked

def box219_gram86 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81772808031253) box219_gram87 box219_gram90
private theorem box219_gram86_checked : box219_gram86.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram78_right = true :=
  Tree.checkToFrom_split_eq box219_gram86_run box219_gram86_left_eq box219_gram86_right_eq box219_gram87_checked box219_gram90_checked

def box219_gram78 : Tree 12 := .split 1 0x9853 1 3 (91834137318189) box219_gram79 box219_gram86
theorem box219_gram78_checked : box219_gram78.checkToFrom (encodedSigns sides) (finish box219Bounds) box219_gram68_right = true :=
  Tree.checkToFrom_split_eq box219_gram78_run box219_gram78_left_eq box219_gram78_right_eq box219_gram79_checked box219_gram86_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
