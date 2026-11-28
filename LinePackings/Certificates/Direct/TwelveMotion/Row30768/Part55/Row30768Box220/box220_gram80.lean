module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part55.Row30768Box220.Bounds

/-! # Motion replay on coherence interval 220
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box220_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram70_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box220_gram80_run0 : Option (Grid 12) := box220_gram80_run0Rows.map Grid.ofRows
private theorem box220_gram80_run0_eq : (box220_gram70_right.bind (run (encodedSigns sides) 1 0x9853)) = box220_gram80_run0 := by decide +kernel

private theorem box220_gram80_run : box220_gram70_right.bind (run (encodedSigns sides) 1 0x9853) = box220_gram80_run0 :=
  box220_gram80_run0_eq

private def box220_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram80_run0 0 0 1 3 (91854581974016) false).map Grid.toRows)
private def box220_gram80_left : Option (Grid 12) := box220_gram80_leftRows.map Grid.ofRows
private theorem box220_gram80_left_eq : splitChild? (encodedSigns sides) box220_gram80_run0 0 0 1 3 (91854581974016) false = box220_gram80_left := by decide +kernel

private def box220_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram80_run0 0 0 1 3 (91854581974016) true).map Grid.toRows)
private def box220_gram80_right : Option (Grid 12) := box220_gram80_rightRows.map Grid.ofRows
private theorem box220_gram80_right_eq : splitChild? (encodedSigns sides) box220_gram80_run0 0 0 1 3 (91854581974016) true = box220_gram80_right := by decide +kernel

private def box220_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031))).map Grid.toRows)
private def box220_gram81_run0 : Option (Grid 12) := box220_gram81_run0Rows.map Grid.ofRows
private theorem box220_gram81_run0_eq : (box220_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031)) = box220_gram81_run0 := by decide +kernel

private theorem box220_gram81_run : box220_gram80_left.bind (run (encodedSigns sides) 8 0x6310a985608380536310809543515031) = box220_gram81_run0 :=
  box220_gram81_run0_eq

private def box220_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram81_run0 0 0 3 5 (-81782143011535) false).map Grid.toRows)
private def box220_gram81_left : Option (Grid 12) := box220_gram81_leftRows.map Grid.ofRows
private theorem box220_gram81_left_eq : splitChild? (encodedSigns sides) box220_gram81_run0 0 0 3 5 (-81782143011535) false = box220_gram81_left := by decide +kernel

private def box220_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram81_run0 0 0 3 5 (-81782143011535) true).map Grid.toRows)
private def box220_gram81_right : Option (Grid 12) := box220_gram81_rightRows.map Grid.ofRows
private theorem box220_gram81_right_eq : splitChild? (encodedSigns sides) box220_gram81_run0 0 0 3 5 (-81782143011535) true = box220_gram81_right := by decide +kernel

private def box220_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram81_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031))).map Grid.toRows)
private def box220_gram82_run0 : Option (Grid 12) := box220_gram82_run0Rows.map Grid.ofRows
private theorem box220_gram82_run0_eq : (box220_gram81_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031)) = box220_gram82_run0 := by decide +kernel

private def box220_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram82_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a75081959153))).map Grid.toRows)
private def box220_gram82_run8 : Option (Grid 12) := box220_gram82_run8Rows.map Grid.ofRows
private theorem box220_gram82_run8_eq : (box220_gram82_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a663816431a75081959153)) = box220_gram82_run8 := by decide +kernel

private def box220_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram82_run8.bind (run (encodedSigns sides) 2 0x43a66431))).map Grid.toRows)
private def box220_gram82_run16 : Option (Grid 12) := box220_gram82_run16Rows.map Grid.ofRows
private theorem box220_gram82_run16_eq : (box220_gram82_run8.bind (run (encodedSigns sides) 2 0x43a66431)) = box220_gram82_run16 := by decide +kernel

private theorem box220_gram82_run : box220_gram81_left.bind (run (encodedSigns sides) 18 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031) = box220_gram82_run16 :=
  run_from_eq (encodedSigns sides) 8 10 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031 box220_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 2 0x43a6643143a6643143a663816431a75081959153 box220_gram82_run8_eq (box220_gram82_run16_eq))

private def box220_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram82_run16 0 0 1 3 (81238856407607) false).map Grid.toRows)
private def box220_gram82_left : Option (Grid 12) := box220_gram82_leftRows.map Grid.ofRows
private theorem box220_gram82_left_eq : splitChild? (encodedSigns sides) box220_gram82_run16 0 0 1 3 (81238856407607) false = box220_gram82_left := by decide +kernel

private def box220_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram82_run16 0 0 1 3 (81238856407607) true).map Grid.toRows)
private def box220_gram82_right : Option (Grid 12) := box220_gram82_rightRows.map Grid.ofRows
private theorem box220_gram82_right_eq : splitChild? (encodedSigns sides) box220_gram82_run16 0 0 1 3 (81238856407607) true = box220_gram82_right := by decide +kernel

private def box220_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram82_left.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310))).map Grid.toRows)
private def box220_gram83_run0 : Option (Grid 12) := box220_gram83_run0Rows.map Grid.ofRows
private theorem box220_gram83_run0_eq : (box220_gram82_left.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310)) = box220_gram83_run0 := by decide +kernel

private def box220_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram83_run0.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a4))).map Grid.toRows)
private def box220_gram83_run8 : Option (Grid 12) := box220_gram83_run8Rows.map Grid.ofRows
private theorem box220_gram83_run8_eq : (box220_gram83_run0.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a4)) = box220_gram83_run8 := by decide +kernel

private def box220_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram83_run8.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082))).map Grid.toRows)
private def box220_gram83_run16 : Option (Grid 12) := box220_gram83_run16Rows.map Grid.ofRows
private theorem box220_gram83_run16_eq : (box220_gram83_run8.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082)) = box220_gram83_run16 := by decide +kernel

private def box220_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram83_run16.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a471549173805370825041873175316431))).map Grid.toRows)
private def box220_gram83_run24 : Option (Grid 12) := box220_gram83_run24Rows.map Grid.ofRows
private theorem box220_gram83_run24_eq : (box220_gram83_run16.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a471549173805370825041873175316431)) = box220_gram83_run24 := by decide +kernel

private def box220_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram83_run24.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a4))).map Grid.toRows)
private def box220_gram83_run32 : Option (Grid 12) := box220_gram83_run32Rows.map Grid.ofRows
private theorem box220_gram83_run32_eq : (box220_gram83_run24.bind (run (encodedSigns sides) 8 0x107371437082734187317130731043a6819573a4)) = box220_gram83_run32 := by decide +kernel

private def box220_gram83_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram83_run32.bind (run (encodedSigns sides) 2 0x10737143))).map Grid.toRows)
private def box220_gram83_run40 : Option (Grid 12) := box220_gram83_run40Rows.map Grid.ofRows
private theorem box220_gram83_run40_eq : (box220_gram83_run32.bind (run (encodedSigns sides) 2 0x10737143)) = box220_gram83_run40 := by decide +kernel

private theorem box220_gram83_run : box220_gram82_left.bind (run (encodedSigns sides) 42 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310) = box220_gram83_run40 :=
  run_from_eq (encodedSigns sides) 8 34 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310 box220_gram83_run0_eq (run_from_eq (encodedSigns sides) 8 26 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a4 box220_gram83_run8_eq (run_from_eq (encodedSigns sides) 8 18 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082 box220_gram83_run16_eq (run_from_eq (encodedSigns sides) 8 10 0x107371437082734187317130731043a6819573a471549173805370825041873175316431 box220_gram83_run24_eq (run_from_eq (encodedSigns sides) 8 2 0x107371437082734187317130731043a6819573a4 box220_gram83_run32_eq (box220_gram83_run40_eq)))))

def box220_gram83 : Tree 12 := .close 42 0x107371437082734187317130731043a6819573a47154917380537082504187317531643140317540731043a673a463a471547082a731873175316431403143a6819573a463a47394915380534351643150316310
private theorem box220_gram83_checked : box220_gram83.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram82_left = true :=
  Tree.checkToFrom_close_eq box220_gram83_run (by decide +kernel)

private def box220_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram82_right.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a4908381538053638143516431503173106310))).map Grid.toRows)
private def box220_gram84_run0 : Option (Grid 12) := box220_gram84_run0Rows.map Grid.ofRows
private theorem box220_gram84_run0_eq : (box220_gram82_right.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a4908381538053638143516431503173106310)) = box220_gram84_run0 := by decide +kernel

private def box220_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram84_run0.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a49083))).map Grid.toRows)
private def box220_gram84_run8 : Option (Grid 12) := box220_gram84_run8Rows.map Grid.ofRows
private theorem box220_gram84_run8_eq : (box220_gram84_run0.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a49083)) = box220_gram84_run8 := by decide +kernel

private def box220_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram84_run8.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a471547082))).map Grid.toRows)
private def box220_gram84_run16 : Option (Grid 12) := box220_gram84_run16Rows.map Grid.ofRows
private theorem box220_gram84_run16_eq : (box220_gram84_run8.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a471547082)) = box220_gram84_run16 := by decide +kernel

private def box220_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram84_run16.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431))).map Grid.toRows)
private def box220_gram84_run24 : Option (Grid 12) := box220_gram84_run24Rows.map Grid.ofRows
private theorem box220_gram84_run24_eq : (box220_gram84_run16.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431)) = box220_gram84_run24 := by decide +kernel

private def box220_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram84_run24.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a4715487937082873140317590))).map Grid.toRows)
private def box220_gram84_run32 : Option (Grid 12) := box220_gram84_run32Rows.map Grid.ofRows
private theorem box220_gram84_run32_eq : (box220_gram84_run24.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a4715487937082873140317590)) = box220_gram84_run32 := by decide +kernel

private def box220_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram84_run32.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082))).map Grid.toRows)
private def box220_gram84_run40 : Option (Grid 12) := box220_gram84_run40Rows.map Grid.ofRows
private theorem box220_gram84_run40_eq : (box220_gram84_run32.bind (run (encodedSigns sides) 8 0x74a3a793a9537310a57471547082a731759075408793a1437082)) = box220_gram84_run40 := by decide +kernel

private def box220_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram84_run40.bind (run (encodedSigns sides) 5 0x74a3a793a9537310a574))).map Grid.toRows)
private def box220_gram84_run48 : Option (Grid 12) := box220_gram84_run48Rows.map Grid.ofRows
private theorem box220_gram84_run48_eq : (box220_gram84_run40.bind (run (encodedSigns sides) 5 0x74a3a793a9537310a574)) = box220_gram84_run48 := by decide +kernel

private theorem box220_gram84_run : box220_gram82_right.bind (run (encodedSigns sides) 53 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a4908381538053638143516431503173106310) = box220_gram84_run48 :=
  run_from_eq (encodedSigns sides) 8 45 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a4908381538053638143516431503173106310 box220_gram84_run0_eq (run_from_eq (encodedSigns sides) 8 37 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a49083 box220_gram84_run8_eq (run_from_eq (encodedSigns sides) 8 29 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a471547082 box220_gram84_run16_eq (run_from_eq (encodedSigns sides) 8 21 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431 box220_gram84_run24_eq (run_from_eq (encodedSigns sides) 8 13 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a4715487937082873140317590 box220_gram84_run32_eq (run_from_eq (encodedSigns sides) 8 5 0x74a3a793a9537310a57471547082a731759075408793a1437082 box220_gram84_run40_eq (box220_gram84_run48_eq))))))

def box220_gram84 : Tree 12 := .close 53 0x74a3a793a9537310a57471547082a731759075408793a1437082731073a47154879370828731403175907540731043a673a47154708287316431403175907540731043a673a4715470828731643140317590a75043a673a4908381538053638143516431503173106310
private theorem box220_gram84_checked : box220_gram84.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram82_right = true :=
  Tree.checkToFrom_close_eq box220_gram84_run (by decide +kernel)

def box220_gram82 : Tree 12 := .split 18 0x43a6643143a6643143a663816431a7508195915375909183908398538153a05380535031 1 3 (81238856407607) box220_gram83 box220_gram84
private theorem box220_gram82_checked : box220_gram82.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram81_left = true :=
  Tree.checkToFrom_split_eq box220_gram82_run box220_gram82_left_eq box220_gram82_right_eq box220_gram83_checked box220_gram84_checked

private def box220_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram81_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a6819591536381643173949183a95398538153805343515031))).map Grid.toRows)
private def box220_gram85_run0 : Option (Grid 12) := box220_gram85_run0Rows.map Grid.ofRows
private theorem box220_gram85_run0_eq : (box220_gram81_right.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a6819591536381643173949183a95398538153805343515031)) = box220_gram85_run0 := by decide +kernel

private def box220_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a68195915363816431))).map Grid.toRows)
private def box220_gram85_run8 : Option (Grid 12) := box220_gram85_run8Rows.map Grid.ofRows
private theorem box220_gram85_run8_eq : (box220_gram85_run0.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a68195915363816431)) = box220_gram85_run8 := by decide +kernel

private def box220_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a793908364317310))).map Grid.toRows)
private def box220_gram85_run16 : Option (Grid 12) := box220_gram85_run16Rows.map Grid.ofRows
private theorem box220_gram85_run16_eq : (box220_gram85_run8.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a793908364317310)) = box220_gram85_run16 := by decide +kernel

private def box220_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431))).map Grid.toRows)
private def box220_gram85_run24 : Option (Grid 12) := box220_gram85_run24Rows.map Grid.ofRows
private theorem box220_gram85_run24_eq : (box220_gram85_run16.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431)) = box220_gram85_run24 := by decide +kernel

private def box220_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a47154917380537082504187317531))).map Grid.toRows)
private def box220_gram85_run32 : Option (Grid 12) := box220_gram85_run32Rows.map Grid.ofRows
private theorem box220_gram85_run32_eq : (box220_gram85_run24.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a47154917380537082504187317531)) = box220_gram85_run32 := by decide +kernel

private def box220_gram85_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a4))).map Grid.toRows)
private def box220_gram85_run40 : Option (Grid 12) := box220_gram85_run40Rows.map Grid.ofRows
private theorem box220_gram85_run40_eq : (box220_gram85_run32.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a4)) = box220_gram85_run40 := by decide +kernel

private def box220_gram85_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run40.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a7939173))).map Grid.toRows)
private def box220_gram85_run48 : Option (Grid 12) := box220_gram85_run48Rows.map Grid.ofRows
private theorem box220_gram85_run48_eq : (box220_gram85_run40.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a7939173)) = box220_gram85_run48 := by decide +kernel

private def box220_gram85_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run48.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a95370828731753164317310))).map Grid.toRows)
private def box220_gram85_run56 : Option (Grid 12) := box220_gram85_run56Rows.map Grid.ofRows
private theorem box220_gram85_run56_eq : (box220_gram85_run48.bind (run (encodedSigns sides) 8 0x43a6819573a463a4a5747154a7939173a95370828731753164317310)) = box220_gram85_run56 := by decide +kernel

private def box220_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_run56.bind (run (encodedSigns sides) 6 0x43a6819573a463a4a5747154))).map Grid.toRows)
private def box220_gram85_run64 : Option (Grid 12) := box220_gram85_run64Rows.map Grid.ofRows
private theorem box220_gram85_run64_eq : (box220_gram85_run56.bind (run (encodedSigns sides) 6 0x43a6819573a463a4a5747154)) = box220_gram85_run64 := by decide +kernel

private theorem box220_gram85_run : box220_gram81_right.bind (run (encodedSigns sides) 70 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a6819591536381643173949183a95398538153805343515031) = box220_gram85_run64 :=
  run_from_eq (encodedSigns sides) 8 62 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a6819591536381643173949183a95398538153805343515031 box220_gram85_run0_eq (run_from_eq (encodedSigns sides) 8 54 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a68195915363816431 box220_gram85_run8_eq (run_from_eq (encodedSigns sides) 8 46 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a793908364317310 box220_gram85_run16_eq (run_from_eq (encodedSigns sides) 8 38 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431 box220_gram85_run24_eq (run_from_eq (encodedSigns sides) 8 30 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a47154917380537082504187317531 box220_gram85_run32_eq (run_from_eq (encodedSigns sides) 8 22 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a4 box220_gram85_run40_eq (run_from_eq (encodedSigns sides) 8 14 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a7939173 box220_gram85_run48_eq (run_from_eq (encodedSigns sides) 8 6 0x43a6819573a463a4a5747154a7939173a95370828731753164317310 box220_gram85_run56_eq (box220_gram85_run64_eq))))))))

private def box220_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram85_run64 0 0 1 3 (81238856407607) false).map Grid.toRows)
private def box220_gram85_left : Option (Grid 12) := box220_gram85_leftRows.map Grid.ofRows
private theorem box220_gram85_left_eq : splitChild? (encodedSigns sides) box220_gram85_run64 0 0 1 3 (81238856407607) false = box220_gram85_left := by decide +kernel

private def box220_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram85_run64 0 0 1 3 (81238856407607) true).map Grid.toRows)
private def box220_gram85_right : Option (Grid 12) := box220_gram85_rightRows.map Grid.ofRows
private theorem box220_gram85_right_eq : splitChild? (encodedSigns sides) box220_gram85_run64 0 0 1 3 (81238856407607) true = box220_gram85_right := by decide +kernel

private def box220_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_left.bind (run (encodedSigns sides) 8 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a1437082435153418731763175316431803173106310))).map Grid.toRows)
private def box220_gram86_run0 : Option (Grid 12) := box220_gram86_run0Rows.map Grid.ofRows
private theorem box220_gram86_run0_eq : (box220_gram85_left.bind (run (encodedSigns sides) 8 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a1437082435153418731763175316431803173106310)) = box220_gram86_run0 := by decide +kernel

private def box220_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram86_run0.bind (run (encodedSigns sides) 8 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a14370824351))).map Grid.toRows)
private def box220_gram86_run8 : Option (Grid 12) := box220_gram86_run8Rows.map Grid.ofRows
private theorem box220_gram86_run8_eq : (box220_gram86_run0.bind (run (encodedSigns sides) 8 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a14370824351)) = box220_gram86_run8 := by decide +kernel

private def box220_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram86_run8.bind (run (encodedSigns sides) 8 0x87628731863176317130731076baa7b6819573a463a4715491a3))).map Grid.toRows)
private def box220_gram86_run16 : Option (Grid 12) := box220_gram86_run16Rows.map Grid.ofRows
private theorem box220_gram86_run16_eq : (box220_gram86_run8.bind (run (encodedSigns sides) 8 0x87628731863176317130731076baa7b6819573a463a4715491a3)) = box220_gram86_run16 := by decide +kernel

private def box220_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram86_run16.bind (run (encodedSigns sides) 5 0x87628731863176317130))).map Grid.toRows)
private def box220_gram86_run24 : Option (Grid 12) := box220_gram86_run24Rows.map Grid.ofRows
private theorem box220_gram86_run24_eq : (box220_gram86_run16.bind (run (encodedSigns sides) 5 0x87628731863176317130)) = box220_gram86_run24 := by decide +kernel

private theorem box220_gram86_run : box220_gram85_left.bind (run (encodedSigns sides) 29 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a1437082435153418731763175316431803173106310) = box220_gram86_run24 :=
  run_from_eq (encodedSigns sides) 8 21 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a1437082435153418731763175316431803173106310 box220_gram86_run0_eq (run_from_eq (encodedSigns sides) 8 13 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a14370824351 box220_gram86_run8_eq (run_from_eq (encodedSigns sides) 8 5 0x87628731863176317130731076baa7b6819573a463a4715491a3 box220_gram86_run16_eq (box220_gram86_run24_eq)))

def box220_gram86 : Tree 12 := .close 29 0x87628731863176317130731076baa7b6819573a463a4715491a3a163a9539153a743a643a1437082435153418731763175316431803173106310
private theorem box220_gram86_checked : box220_gram86.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram85_left = true :=
  Tree.checkToFrom_close_eq box220_gram86_run (by decide +kernel)

private def box220_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram85_right.bind (run (encodedSigns sides) 8 0x73417130731043a673a47154708243518731753164316310))).map Grid.toRows)
private def box220_gram87_run0 : Option (Grid 12) := box220_gram87_run0Rows.map Grid.ofRows
private theorem box220_gram87_run0_eq : (box220_gram85_right.bind (run (encodedSigns sides) 8 0x73417130731043a673a47154708243518731753164316310)) = box220_gram87_run0 := by decide +kernel

private def box220_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram87_run0.bind (run (encodedSigns sides) 4 0x73417130731043a6))).map Grid.toRows)
private def box220_gram87_run8 : Option (Grid 12) := box220_gram87_run8Rows.map Grid.ofRows
private theorem box220_gram87_run8_eq : (box220_gram87_run0.bind (run (encodedSigns sides) 4 0x73417130731043a6)) = box220_gram87_run8 := by decide +kernel

private theorem box220_gram87_run : box220_gram85_right.bind (run (encodedSigns sides) 12 0x73417130731043a673a47154708243518731753164316310) = box220_gram87_run8 :=
  run_from_eq (encodedSigns sides) 8 4 0x73417130731043a673a47154708243518731753164316310 box220_gram87_run0_eq (box220_gram87_run8_eq)

def box220_gram87 : Tree 12 := .close 12 0x73417130731043a673a47154708243518731753164316310
private theorem box220_gram87_checked : box220_gram87.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram85_right = true :=
  Tree.checkToFrom_close_eq box220_gram87_run (by decide +kernel)

def box220_gram85 : Tree 12 := .split 70 0x43a6819573a463a4a5747154a7939173a9537082873175316431731043a6819573a463a4a5747154a79391737082873175316431731043a6819573a463a471549173805370825041873175316431403143a673a463a4715475316431759043a673a463a4a79390836431731043a66381643143a6819591536381643173949183a95398538153805343515031 1 3 (81238856407607) box220_gram86 box220_gram87
private theorem box220_gram85_checked : box220_gram85.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram81_right = true :=
  Tree.checkToFrom_split_eq box220_gram85_run box220_gram85_left_eq box220_gram85_right_eq box220_gram86_checked box220_gram87_checked

def box220_gram81 : Tree 12 := .split 8 0x6310a985608380536310809543515031 3 5 (-81782143011535) box220_gram82 box220_gram85
private theorem box220_gram81_checked : box220_gram81.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram80_left = true :=
  Tree.checkToFrom_split_eq box220_gram81_run box220_gram81_left_eq box220_gram81_right_eq box220_gram82_checked box220_gram85_checked

private def box220_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram80_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130))).map Grid.toRows)
private def box220_gram88_run0 : Option (Grid 12) := box220_gram88_run0Rows.map Grid.ofRows
private theorem box220_gram88_run0_eq : (box220_gram80_right.bind (run (encodedSigns sides) 8 0x638181636531603163108095a98560212130)) = box220_gram88_run0 := by decide +kernel

private def box220_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram88_run0.bind (run (encodedSigns sides) 1 0x6381))).map Grid.toRows)
private def box220_gram88_run8 : Option (Grid 12) := box220_gram88_run8Rows.map Grid.ofRows
private theorem box220_gram88_run8_eq : (box220_gram88_run0.bind (run (encodedSigns sides) 1 0x6381)) = box220_gram88_run8 := by decide +kernel

private theorem box220_gram88_run : box220_gram80_right.bind (run (encodedSigns sides) 9 0x638181636531603163108095a98560212130) = box220_gram88_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x638181636531603163108095a98560212130 box220_gram88_run0_eq (box220_gram88_run8_eq)

private def box220_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram88_run8 0 0 3 5 (-81782143011535) false).map Grid.toRows)
private def box220_gram88_left : Option (Grid 12) := box220_gram88_leftRows.map Grid.ofRows
private theorem box220_gram88_left_eq : splitChild? (encodedSigns sides) box220_gram88_run8 0 0 3 5 (-81782143011535) false = box220_gram88_left := by decide +kernel

private def box220_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram88_run8 0 0 3 5 (-81782143011535) true).map Grid.toRows)
private def box220_gram88_right : Option (Grid 12) := box220_gram88_rightRows.map Grid.ofRows
private theorem box220_gram88_right_eq : splitChild? (encodedSigns sides) box220_gram88_run8 0 0 3 5 (-81782143011535) true = box220_gram88_right := by decide +kernel

private def box220_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram88_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531))).map Grid.toRows)
private def box220_gram89_run0 : Option (Grid 12) := box220_gram89_run0Rows.map Grid.ofRows
private theorem box220_gram89_run0_eq : (box220_gram88_left.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531)) = box220_gram89_run0 := by decide +kernel

private def box220_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram89_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a893))).map Grid.toRows)
private def box220_gram89_run8 : Option (Grid 12) := box220_gram89_run8Rows.map Grid.ofRows
private theorem box220_gram89_run8_eq : (box220_gram89_run0.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a893)) = box220_gram89_run8 := by decide +kernel

private def box220_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram89_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450))).map Grid.toRows)
private def box220_gram89_run16 : Option (Grid 12) := box220_gram89_run16Rows.map Grid.ofRows
private theorem box220_gram89_run16_eq : (box220_gram89_run8.bind (run (encodedSigns sides) 8 0x731071547540409773a440317590a7509450)) = box220_gram89_run16 := by decide +kernel

private def box220_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram89_run16.bind (run (encodedSigns sides) 1 0x7310))).map Grid.toRows)
private def box220_gram89_run24 : Option (Grid 12) := box220_gram89_run24Rows.map Grid.ofRows
private theorem box220_gram89_run24_eq : (box220_gram89_run16.bind (run (encodedSigns sides) 1 0x7310)) = box220_gram89_run24 := by decide +kernel

private theorem box220_gram89_run : box220_gram88_left.bind (run (encodedSigns sides) 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531) = box220_gram89_run24 :=
  run_from_eq (encodedSigns sides) 8 17 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531 box220_gram89_run0_eq (run_from_eq (encodedSigns sides) 8 9 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a893 box220_gram89_run8_eq (run_from_eq (encodedSigns sides) 8 1 0x731071547540409773a440317590a7509450 box220_gram89_run16_eq (box220_gram89_run24_eq)))

private def box220_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram89_run24 0 0 1 3 (102470307540425) false).map Grid.toRows)
private def box220_gram89_left : Option (Grid 12) := box220_gram89_leftRows.map Grid.ofRows
private theorem box220_gram89_left_eq : splitChild? (encodedSigns sides) box220_gram89_run24 0 0 1 3 (102470307540425) false = box220_gram89_left := by decide +kernel

private def box220_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram89_run24 0 0 1 3 (102470307540425) true).map Grid.toRows)
private def box220_gram89_right : Option (Grid 12) := box220_gram89_rightRows.map Grid.ofRows
private theorem box220_gram89_right_eq : splitChild? (encodedSigns sides) box220_gram89_run24 0 0 1 3 (102470307540425) true = box220_gram89_right := by decide +kernel

private def box220_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram89_left.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a4658381637643706250616451435176316531603140316310))).map Grid.toRows)
private def box220_gram90_run0 : Option (Grid 12) := box220_gram90_run0Rows.map Grid.ofRows
private theorem box220_gram90_run0_eq : (box220_gram89_left.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a4658381637643706250616451435176316531603140316310)) = box220_gram90_run0 := by decide +kernel

private def box220_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram90_run0.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a46583816376437062))).map Grid.toRows)
private def box220_gram90_run8 : Option (Grid 12) := box220_gram90_run8Rows.map Grid.ofRows
private theorem box220_gram90_run8_eq : (box220_gram90_run0.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a46583816376437062)) = box220_gram90_run8 := by decide +kernel

private def box220_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram90_run8.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370627631759094507540731071547062638150617631))).map Grid.toRows)
private def box220_gram90_run16 : Option (Grid 12) := box220_gram90_run16Rows.map Grid.ofRows
private theorem box220_gram90_run16_eq : (box220_gram90_run8.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370627631759094507540731071547062638150617631)) = box220_gram90_run16 := by decide +kernel

private def box220_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram90_run16.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590))).map Grid.toRows)
private def box220_gram90_run24 : Option (Grid 12) := box220_gram90_run24Rows.map Grid.ofRows
private theorem box220_gram90_run24_eq : (box220_gram90_run16.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590)) = box220_gram90_run24 := by decide +kernel

private def box220_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram90_run24.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310))).map Grid.toRows)
private def box220_gram90_run32 : Option (Grid 12) := box220_gram90_run32Rows.map Grid.ofRows
private theorem box220_gram90_run32_eq : (box220_gram90_run24.bind (run (encodedSigns sides) 8 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310)) = box220_gram90_run32 := by decide +kernel

private def box220_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram90_run32.bind (run (encodedSigns sides) 7 0xba9797a3a793a953731073a5a574))).map Grid.toRows)
private def box220_gram90_run40 : Option (Grid 12) := box220_gram90_run40Rows.map Grid.ofRows
private theorem box220_gram90_run40_eq : (box220_gram90_run32.bind (run (encodedSigns sides) 7 0xba9797a3a793a953731073a5a574)) = box220_gram90_run40 := by decide +kernel

private theorem box220_gram90_run : box220_gram89_left.bind (run (encodedSigns sides) 47 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a4658381637643706250616451435176316531603140316310) = box220_gram90_run40 :=
  run_from_eq (encodedSigns sides) 8 39 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a4658381637643706250616451435176316531603140316310 box220_gram90_run0_eq (run_from_eq (encodedSigns sides) 8 31 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a46583816376437062 box220_gram90_run8_eq (run_from_eq (encodedSigns sides) 8 23 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a79370627631759094507540731071547062638150617631 box220_gram90_run16_eq (run_from_eq (encodedSigns sides) 8 15 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a793706276317590 box220_gram90_run24_eq (run_from_eq (encodedSigns sides) 8 7 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310 box220_gram90_run32_eq (box220_gram90_run40_eq)))))

def box220_gram90 : Tree 12 := .close 47 0xba9797a3a793a953731073a5a5747154a793a95370627631759075407310409773a5a5747154a7937062763175909450754073107154706263815061763140317590754073a4658381637643706250616451435176316531603140316310
private theorem box220_gram90_checked : box220_gram90.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram89_left = true :=
  Tree.checkToFrom_close_eq box220_gram90_run (by decide +kernel)

private def box220_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram89_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box220_gram91_run0 : Option (Grid 12) := box220_gram91_run0Rows.map Grid.ofRows
private theorem box220_gram91_run0_eq : (box220_gram89_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box220_gram91_run0 := by decide +kernel

private theorem box220_gram91_run : box220_gram89_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box220_gram91_run0 :=
  box220_gram91_run0_eq

def box220_gram91 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box220_gram91_checked : box220_gram91.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram89_right = true :=
  Tree.checkToFrom_close_eq box220_gram91_run (by decide +kernel)

def box220_gram89 : Tree 12 := .split 25 0x731071547540409773a440317590a750945043a650616451a0314031759065a8a8939083a9539853a1538053506143516531 1 3 (102470307540425) box220_gram90 box220_gram91
private theorem box220_gram89_checked : box220_gram89.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram88_left = true :=
  Tree.checkToFrom_split_eq box220_gram89_run box220_gram89_left_eq box220_gram89_right_eq box220_gram90_checked box220_gram91_checked

private def box220_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram88_right.bind (run (encodedSigns sides) 7 0xa750759043a6a053506164516583))).map Grid.toRows)
private def box220_gram92_run0 : Option (Grid 12) := box220_gram92_run0Rows.map Grid.ofRows
private theorem box220_gram92_run0_eq : (box220_gram88_right.bind (run (encodedSigns sides) 7 0xa750759043a6a053506164516583)) = box220_gram92_run0 := by decide +kernel

private theorem box220_gram92_run : box220_gram88_right.bind (run (encodedSigns sides) 7 0xa750759043a6a053506164516583) = box220_gram92_run0 :=
  box220_gram92_run0_eq

private def box220_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram92_run0 0 0 1 3 (102470307540425) false).map Grid.toRows)
private def box220_gram92_left : Option (Grid 12) := box220_gram92_leftRows.map Grid.ofRows
private theorem box220_gram92_left_eq : splitChild? (encodedSigns sides) box220_gram92_run0 0 0 1 3 (102470307540425) false = box220_gram92_left := by decide +kernel

private def box220_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box220_gram92_run0 0 0 1 3 (102470307540425) true).map Grid.toRows)
private def box220_gram92_right : Option (Grid 12) := box220_gram92_rightRows.map Grid.ofRows
private theorem box220_gram92_right_eq : splitChild? (encodedSigns sides) box220_gram92_run0 0 0 1 3 (102470307540425) true = box220_gram92_right := by decide +kernel

private def box220_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram92_left.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053a143a043645143516531503140316310))).map Grid.toRows)
private def box220_gram93_run0 : Option (Grid 12) := box220_gram93_run0Rows.map Grid.ofRows
private theorem box220_gram93_run0_eq : (box220_gram92_left.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053a143a043645143516531503140316310)) = box220_gram93_run0 := by decide +kernel

private def box220_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram93_run0.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053))).map Grid.toRows)
private def box220_gram93_run8 : Option (Grid 12) := box220_gram93_run8Rows.map Grid.ofRows
private theorem box220_gram93_run8_eq : (box220_gram93_run0.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053)) = box220_gram93_run8 := by decide +kernel

private def box220_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram93_run8.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a1637082))).map Grid.toRows)
private def box220_gram93_run16 : Option (Grid 12) := box220_gram93_run16Rows.map Grid.ofRows
private theorem box220_gram93_run16_eq : (box220_gram93_run8.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a1637082)) = box220_gram93_run16 := by decide +kernel

private def box220_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram93_run16.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631))).map Grid.toRows)
private def box220_gram93_run24 : Option (Grid 12) := box220_gram93_run24Rows.map Grid.ofRows
private theorem box220_gram93_run24_eq : (box220_gram93_run16.bind (run (encodedSigns sides) 8 0xa0737053a743a0437062754173417631)) = box220_gram93_run24 := by decide +kernel

private theorem box220_gram93_run : box220_gram92_left.bind (run (encodedSigns sides) 32 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053a143a043645143516531503140316310) = box220_gram93_run24 :=
  run_from_eq (encodedSigns sides) 8 24 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053a143a043645143516531503140316310 box220_gram93_run0_eq (run_from_eq (encodedSigns sides) 8 16 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053 box220_gram93_run8_eq (run_from_eq (encodedSigns sides) 8 8 0xa0737053a743a0437062754173417631403175407130731073a471a4a1637082 box220_gram93_run16_eq (box220_gram93_run24_eq)))

def box220_gram93 : Tree 12 := .close 32 0xa0737053a743a0437062754173417631403175407130731073a471a4a16370828731a7507350754043a673a481538053a143a043645143516531503140316310
private theorem box220_gram93_checked : box220_gram93.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram92_left = true :=
  Tree.checkToFrom_close_eq box220_gram93_run (by decide +kernel)

private def box220_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box220_gram92_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310))).map Grid.toRows)
private def box220_gram94_run0 : Option (Grid 12) := box220_gram94_run0Rows.map Grid.ofRows
private theorem box220_gram94_run0_eq : (box220_gram92_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310)) = box220_gram94_run0 := by decide +kernel

private theorem box220_gram94_run : box220_gram92_right.bind (run (encodedSigns sides) 7 0x6021213032862186638186316310) = box220_gram94_run0 :=
  box220_gram94_run0_eq

def box220_gram94 : Tree 12 := .close 7 0x6021213032862186638186316310
private theorem box220_gram94_checked : box220_gram94.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram92_right = true :=
  Tree.checkToFrom_close_eq box220_gram94_run (by decide +kernel)

def box220_gram92 : Tree 12 := .split 7 0xa750759043a6a053506164516583 1 3 (102470307540425) box220_gram93 box220_gram94
private theorem box220_gram92_checked : box220_gram92.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram88_right = true :=
  Tree.checkToFrom_split_eq box220_gram92_run box220_gram92_left_eq box220_gram92_right_eq box220_gram93_checked box220_gram94_checked

def box220_gram88 : Tree 12 := .split 9 0x638181636531603163108095a98560212130 3 5 (-81782143011535) box220_gram89 box220_gram92
private theorem box220_gram88_checked : box220_gram88.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram80_right = true :=
  Tree.checkToFrom_split_eq box220_gram88_run box220_gram88_left_eq box220_gram88_right_eq box220_gram89_checked box220_gram92_checked

def box220_gram80 : Tree 12 := .split 1 0x9853 1 3 (91854581974016) box220_gram81 box220_gram88
theorem box220_gram80_checked : box220_gram80.checkToFrom (encodedSigns sides) (finish box220Bounds) box220_gram70_right = true :=
  Tree.checkToFrom_split_eq box220_gram80_run box220_gram80_left_eq box220_gram80_right_eq box220_gram81_checked box220_gram88_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
