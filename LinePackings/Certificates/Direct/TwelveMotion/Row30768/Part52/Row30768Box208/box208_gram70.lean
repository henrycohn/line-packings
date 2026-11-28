module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part52.Row30768Box208.Bounds

/-! # Motion replay on coherence interval 208
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box208_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram62_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box208_gram70_run0 : Option (Grid 12) := box208_gram70_run0Rows.map Grid.ofRows
private theorem box208_gram70_run0_eq : (box208_gram62_right.bind (run (encodedSigns sides) 1 0x9853)) = box208_gram70_run0 := by decide +kernel

private theorem box208_gram70_run : box208_gram62_right.bind (run (encodedSigns sides) 1 0x9853) = box208_gram70_run0 :=
  box208_gram70_run0_eq

private def box208_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram70_run0 0 0 1 3 (91608252877329) false).map Grid.toRows)
private def box208_gram70_left : Option (Grid 12) := box208_gram70_leftRows.map Grid.ofRows
private theorem box208_gram70_left_eq : splitChild? (encodedSigns sides) box208_gram70_run0 0 0 1 3 (91608252877329) false = box208_gram70_left := by decide +kernel

private def box208_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram70_run0 0 0 1 3 (91608252877329) true).map Grid.toRows)
private def box208_gram70_right : Option (Grid 12) := box208_gram70_rightRows.map Grid.ofRows
private theorem box208_gram70_right_eq : splitChild? (encodedSigns sides) box208_gram70_run0 0 0 1 3 (91608252877329) true = box208_gram70_right := by decide +kernel

private def box208_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram70_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a664316310a98560838053638163108095815343515031))).map Grid.toRows)
private def box208_gram71_run0 : Option (Grid 12) := box208_gram71_run0Rows.map Grid.ofRows
private theorem box208_gram71_run0_eq : (box208_gram70_left.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a664316310a98560838053638163108095815343515031)) = box208_gram71_run0 := by decide +kernel

private def box208_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram71_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a664316310a985))).map Grid.toRows)
private def box208_gram71_run8 : Option (Grid 12) := box208_gram71_run8Rows.map Grid.ofRows
private theorem box208_gram71_run8_eq : (box208_gram71_run0.bind (run (encodedSigns sides) 8 0x43a6643143a6643143a6643143a6643143a664316310a985)) = box208_gram71_run8 := by decide +kernel

private def box208_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram71_run8.bind (run (encodedSigns sides) 4 0x43a6643143a66431))).map Grid.toRows)
private def box208_gram71_run16 : Option (Grid 12) := box208_gram71_run16Rows.map Grid.ofRows
private theorem box208_gram71_run16_eq : (box208_gram71_run8.bind (run (encodedSigns sides) 4 0x43a6643143a66431)) = box208_gram71_run16 := by decide +kernel

private theorem box208_gram71_run : box208_gram70_left.bind (run (encodedSigns sides) 20 0x43a6643143a6643143a6643143a6643143a664316310a98560838053638163108095815343515031) = box208_gram71_run16 :=
  run_from_eq (encodedSigns sides) 8 12 0x43a6643143a6643143a6643143a6643143a664316310a98560838053638163108095815343515031 box208_gram71_run0_eq (run_from_eq (encodedSigns sides) 8 4 0x43a6643143a6643143a6643143a6643143a664316310a985 box208_gram71_run8_eq (box208_gram71_run16_eq))

private def box208_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram71_run16 0 0 3 5 (-81669243929701) false).map Grid.toRows)
private def box208_gram71_left : Option (Grid 12) := box208_gram71_leftRows.map Grid.ofRows
private theorem box208_gram71_left_eq : splitChild? (encodedSigns sides) box208_gram71_run16 0 0 3 5 (-81669243929701) false = box208_gram71_left := by decide +kernel

private def box208_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram71_run16 0 0 3 5 (-81669243929701) true).map Grid.toRows)
private def box208_gram71_right : Option (Grid 12) := box208_gram71_rightRows.map Grid.ofRows
private theorem box208_gram71_right_eq : splitChild? (encodedSigns sides) box208_gram71_run16 0 0 3 5 (-81669243929701) true = box208_gram71_right := by decide +kernel

private def box208_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram71_left.bind (run (encodedSigns sides) 8 0xa750819591536381918398538153a0535031))).map Grid.toRows)
private def box208_gram72_run0 : Option (Grid 12) := box208_gram72_run0Rows.map Grid.ofRows
private theorem box208_gram72_run0_eq : (box208_gram71_left.bind (run (encodedSigns sides) 8 0xa750819591536381918398538153a0535031)) = box208_gram72_run0 := by decide +kernel

private def box208_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram72_run0.bind (run (encodedSigns sides) 1 0xa750))).map Grid.toRows)
private def box208_gram72_run8 : Option (Grid 12) := box208_gram72_run8Rows.map Grid.ofRows
private theorem box208_gram72_run8_eq : (box208_gram72_run0.bind (run (encodedSigns sides) 1 0xa750)) = box208_gram72_run8 := by decide +kernel

private theorem box208_gram72_run : box208_gram71_left.bind (run (encodedSigns sides) 9 0xa750819591536381918398538153a0535031) = box208_gram72_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0xa750819591536381918398538153a0535031 box208_gram72_run0_eq (box208_gram72_run8_eq)

private def box208_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram72_run8 0 0 1 3 (80899801465436) false).map Grid.toRows)
private def box208_gram72_left : Option (Grid 12) := box208_gram72_leftRows.map Grid.ofRows
private theorem box208_gram72_left_eq : splitChild? (encodedSigns sides) box208_gram72_run8 0 0 1 3 (80899801465436) false = box208_gram72_left := by decide +kernel

private def box208_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram72_run8 0 0 1 3 (80899801465436) true).map Grid.toRows)
private def box208_gram72_right : Option (Grid 12) := box208_gram72_rightRows.map Grid.ofRows
private theorem box208_gram72_right_eq : splitChild? (encodedSigns sides) box208_gram72_run8 0 0 1 3 (80899801465436) true = box208_gram72_right := by decide +kernel

private def box208_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram72_left.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a4739490839153815380534351643150316310))).map Grid.toRows)
private def box208_gram73_run0 : Option (Grid 12) := box208_gram73_run0Rows.map Grid.ofRows
private theorem box208_gram73_run0_eq : (box208_gram72_left.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a4739490839153815380534351643150316310)) = box208_gram73_run0 := by decide +kernel

private def box208_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram73_run0.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a47394))).map Grid.toRows)
private def box208_gram73_run8 : Option (Grid 12) := box208_gram73_run8Rows.map Grid.ofRows
private theorem box208_gram73_run8_eq : (box208_gram73_run0.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a47394)) = box208_gram73_run8 := by decide +kernel

private def box208_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram73_run8.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531))).map Grid.toRows)
private def box208_gram73_run16 : Option (Grid 12) := box208_gram73_run16Rows.map Grid.ofRows
private theorem box208_gram73_run16_eq : (box208_gram73_run8.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531)) = box208_gram73_run16 := by decide +kernel

private def box208_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram73_run16.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540))).map Grid.toRows)
private def box208_gram73_run24 : Option (Grid 12) := box208_gram73_run24Rows.map Grid.ofRows
private theorem box208_gram73_run24_eq : (box208_gram73_run16.bind (run (encodedSigns sides) 8 0x54314370317073a4715470828731753140317540)) = box208_gram73_run24 := by decide +kernel

private def box208_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram73_run24.bind (run (encodedSigns sides) 2 0x54314370))).map Grid.toRows)
private def box208_gram73_run32 : Option (Grid 12) := box208_gram73_run32Rows.map Grid.ofRows
private theorem box208_gram73_run32_eq : (box208_gram73_run24.bind (run (encodedSigns sides) 2 0x54314370)) = box208_gram73_run32 := by decide +kernel

private theorem box208_gram73_run : box208_gram72_left.bind (run (encodedSigns sides) 34 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a4739490839153815380534351643150316310) = box208_gram73_run32 :=
  run_from_eq (encodedSigns sides) 8 26 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a4739490839153815380534351643150316310 box208_gram73_run0_eq (run_from_eq (encodedSigns sides) 8 18 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a47394 box208_gram73_run8_eq (run_from_eq (encodedSigns sides) 8 10 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531 box208_gram73_run16_eq (run_from_eq (encodedSigns sides) 8 2 0x54314370317073a4715470828731753140317540 box208_gram73_run24_eq (box208_gram73_run32_eq))))

def box208_gram73 : Tree 12 := .close 34 0x54314370317073a4715470828731753140317540731043a6819573a47154708287317531643140317590a75043a673a463a4739490839153815380534351643150316310
private theorem box208_gram73_checked : box208_gram73.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram72_left = true :=
  Tree.checkToFrom_close_eq box208_gram73_run (by decide +kernel)

private def box208_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram72_right.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a490838153805363814351a73164315031a13073106310))).map Grid.toRows)
private def box208_gram74_run0 : Option (Grid 12) := box208_gram74_run0Rows.map Grid.ofRows
private theorem box208_gram74_run0_eq : (box208_gram72_right.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a490838153805363814351a73164315031a13073106310)) = box208_gram74_run0 := by decide +kernel

private def box208_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run0.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a4908381538053))).map Grid.toRows)
private def box208_gram74_run8 : Option (Grid 12) := box208_gram74_run8Rows.map Grid.ofRows
private theorem box208_gram74_run8_eq : (box208_gram74_run0.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a4908381538053)) = box208_gram74_run8 := by decide +kernel

private def box208_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run8.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a04370828731))).map Grid.toRows)
private def box208_gram74_run16 : Option (Grid 12) := box208_gram74_run16Rows.map Grid.ofRows
private theorem box208_gram74_run16_eq : (box208_gram74_run8.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a04370828731)) = box208_gram74_run16 := by decide +kernel

private def box208_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run16.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a750))).map Grid.toRows)
private def box208_gram74_run24 : Option (Grid 12) := box208_gram74_run24Rows.map Grid.ofRows
private theorem box208_gram74_run24_eq : (box208_gram74_run16.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a750)) = box208_gram74_run24 := by decide +kernel

private def box208_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run24.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4))).map Grid.toRows)
private def box208_gram74_run32 : Option (Grid 12) := box208_gram74_run32Rows.map Grid.ofRows
private theorem box208_gram74_run32_eq : (box208_gram74_run24.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4)) = box208_gram74_run32 := by decide +kernel

private def box208_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run32.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a953))).map Grid.toRows)
private def box208_gram74_run40 : Option (Grid 12) := box208_gram74_run40Rows.map Grid.ofRows
private theorem box208_gram74_run40_eq : (box208_gram74_run32.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a953)) = box208_gram74_run40 := by decide +kernel

private def box208_gram74_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run40.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a053708280725071754170317590))).map Grid.toRows)
private def box208_gram74_run48 : Option (Grid 12) := box208_gram74_run48Rows.map Grid.ofRows
private theorem box208_gram74_run48_eq : (box208_gram74_run40.bind (run (encodedSigns sides) 8 0x70a3a793a973a073a9539753a053708280725071754170317590)) = box208_gram74_run48 := by decide +kernel

private def box208_gram74_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram74_run48.bind (run (encodedSigns sides) 5 0x70a3a793a973a073a953))).map Grid.toRows)
private def box208_gram74_run56 : Option (Grid 12) := box208_gram74_run56Rows.map Grid.ofRows
private theorem box208_gram74_run56_eq : (box208_gram74_run48.bind (run (encodedSigns sides) 5 0x70a3a793a973a073a953)) = box208_gram74_run56 := by decide +kernel

private theorem box208_gram74_run : box208_gram72_right.bind (run (encodedSigns sides) 61 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a490838153805363814351a73164315031a13073106310) = box208_gram74_run56 :=
  run_from_eq (encodedSigns sides) 8 53 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a490838153805363814351a73164315031a13073106310 box208_gram74_run0_eq (run_from_eq (encodedSigns sides) 8 45 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a4908381538053 box208_gram74_run8_eq (run_from_eq (encodedSigns sides) 8 37 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a04370828731 box208_gram74_run16_eq (run_from_eq (encodedSigns sides) 8 29 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a750 box208_gram74_run24_eq (run_from_eq (encodedSigns sides) 8 21 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4 box208_gram74_run32_eq (run_from_eq (encodedSigns sides) 8 13 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a953 box208_gram74_run40_eq (run_from_eq (encodedSigns sides) 8 5 0x70a3a793a973a073a9539753a053708280725071754170317590 box208_gram74_run48_eq (box208_gram74_run56_eq)))))))

def box208_gram74 : Tree 12 := .close 61 0x70a3a793a973a073a9539753a0537082807250717541703175907130731073a4a5747154a7938793a95370828731759097507540731043a673a4a574715470828731643140317590a7507540731043a673a47154a0437082873164314031759043a673a490838153805363814351a73164315031a13073106310
private theorem box208_gram74_checked : box208_gram74.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram72_right = true :=
  Tree.checkToFrom_close_eq box208_gram74_run (by decide +kernel)

def box208_gram72 : Tree 12 := .split 9 0xa750819591536381918398538153a0535031 1 3 (80899801465436) box208_gram73 box208_gram74
private theorem box208_gram72_checked : box208_gram72.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram71_left = true :=
  Tree.checkToFrom_split_eq box208_gram72_run box208_gram72_left_eq box208_gram72_right_eq box208_gram73_checked box208_gram74_checked

private def box208_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram71_right.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794739491839083a9539853805343515031))).map Grid.toRows)
private def box208_gram75_run0 : Option (Grid 12) := box208_gram75_run0Rows.map Grid.ofRows
private theorem box208_gram75_run0_eq : (box208_gram71_right.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794739491839083a9539853805343515031)) = box208_gram75_run0 := by decide +kernel

private def box208_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run0.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794))).map Grid.toRows)
private def box208_gram75_run8 : Option (Grid 12) := box208_gram75_run8Rows.map Grid.ofRows
private theorem box208_gram75_run8_eq : (box208_gram75_run0.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794)) = box208_gram75_run8 := by decide +kernel

private def box208_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run8.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173))).map Grid.toRows)
private def box208_gram75_run16 : Option (Grid 12) := box208_gram75_run16Rows.map Grid.ofRows
private theorem box208_gram75_run16_eq : (box208_gram75_run8.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173)) = box208_gram75_run16 := by decide +kernel

private def box208_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run16.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537082504187317531))).map Grid.toRows)
private def box208_gram75_run24 : Option (Grid 12) := box208_gram75_run24Rows.map Grid.ofRows
private theorem box208_gram75_run24_eq : (box208_gram75_run16.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537082504187317531)) = box208_gram75_run24 := by decide +kernel

private def box208_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run24.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a4))).map Grid.toRows)
private def box208_gram75_run32 : Option (Grid 12) := box208_gram75_run32Rows.map Grid.ofRows
private theorem box208_gram75_run32_eq : (box208_gram75_run24.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a4)) = box208_gram75_run32 := by decide +kernel

private def box208_gram75_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run32.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a4715491738053754370825041))).map Grid.toRows)
private def box208_gram75_run40 : Option (Grid 12) := box208_gram75_run40Rows.map Grid.ofRows
private theorem box208_gram75_run40_eq : (box208_gram75_run32.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a4715491738053754370825041)) = box208_gram75_run40 := by decide +kernel

private def box208_gram75_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run40.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a68195))).map Grid.toRows)
private def box208_gram75_run48 : Option (Grid 12) := box208_gram75_run48Rows.map Grid.ofRows
private theorem box208_gram75_run48_eq : (box208_gram75_run40.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a68195)) = box208_gram75_run48 := by decide +kernel

private def box208_gram75_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run48.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a471549173805375437082))).map Grid.toRows)
private def box208_gram75_run56 : Option (Grid 12) := box208_gram75_run56Rows.map Grid.ofRows
private theorem box208_gram75_run56_eq : (box208_gram75_run48.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a471549173805375437082)) = box208_gram75_run56 := by decide +kernel

private def box208_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run56.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6))).map Grid.toRows)
private def box208_gram75_run64 : Option (Grid 12) := box208_gram75_run64Rows.map Grid.ofRows
private theorem box208_gram75_run64_eq : (box208_gram75_run56.bind (run (encodedSigns sides) 8 0x4153317043a673a471547543708243518731753164313170731043a6)) = box208_gram75_run64 := by decide +kernel

private def box208_gram75_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram75_run64.bind (run (encodedSigns sides) 6 0x4153317043a673a471547543))).map Grid.toRows)
private def box208_gram75_run72 : Option (Grid 12) := box208_gram75_run72Rows.map Grid.ofRows
private theorem box208_gram75_run72_eq : (box208_gram75_run64.bind (run (encodedSigns sides) 6 0x4153317043a673a471547543)) = box208_gram75_run72 := by decide +kernel

private theorem box208_gram75_run : box208_gram71_right.bind (run (encodedSigns sides) 78 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794739491839083a9539853805343515031) = box208_gram75_run72 :=
  run_from_eq (encodedSigns sides) 8 70 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794739491839083a9539853805343515031 box208_gram75_run0_eq (run_from_eq (encodedSigns sides) 8 62 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794 box208_gram75_run8_eq (run_from_eq (encodedSigns sides) 8 54 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a471549173 box208_gram75_run16_eq (run_from_eq (encodedSigns sides) 8 46 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537082504187317531 box208_gram75_run24_eq (run_from_eq (encodedSigns sides) 8 38 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a4 box208_gram75_run32_eq (run_from_eq (encodedSigns sides) 8 30 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a4715491738053754370825041 box208_gram75_run40_eq (run_from_eq (encodedSigns sides) 8 22 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a68195 box208_gram75_run48_eq (run_from_eq (encodedSigns sides) 8 14 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a471549173805375437082 box208_gram75_run56_eq (run_from_eq (encodedSigns sides) 8 6 0x4153317043a673a471547543708243518731753164313170731043a6 box208_gram75_run64_eq (box208_gram75_run72_eq)))))))))

def box208_gram75 : Tree 12 := .close 78 0x4153317043a673a471547543708243518731753164313170731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a47154917380537543708250418731753164314031731043a6819573a463a471549173805370825041873175316431403143a6819573a463a4715491739153a73175316431759073a463a4a794739491839083a9539853805343515031
private theorem box208_gram75_checked : box208_gram75.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram71_right = true :=
  Tree.checkToFrom_close_eq box208_gram75_run (by decide +kernel)

def box208_gram71 : Tree 12 := .split 20 0x43a6643143a6643143a6643143a6643143a664316310a98560838053638163108095815343515031 3 5 (-81669243929701) box208_gram72 box208_gram75
private theorem box208_gram71_checked : box208_gram71.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram70_left = true :=
  Tree.checkToFrom_split_eq box208_gram71_run box208_gram71_left_eq box208_gram71_right_eq box208_gram72_checked box208_gram75_checked

private def box208_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram70_right.bind (run (encodedSigns sides) 8 0x6381a186a985816386316531603163108095602121307310))).map Grid.toRows)
private def box208_gram76_run0 : Option (Grid 12) := box208_gram76_run0Rows.map Grid.ofRows
private theorem box208_gram76_run0_eq : (box208_gram70_right.bind (run (encodedSigns sides) 8 0x6381a186a985816386316531603163108095602121307310)) = box208_gram76_run0 := by decide +kernel

private def box208_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram76_run0.bind (run (encodedSigns sides) 4 0x6381a186a9858163))).map Grid.toRows)
private def box208_gram76_run8 : Option (Grid 12) := box208_gram76_run8Rows.map Grid.ofRows
private theorem box208_gram76_run8_eq : (box208_gram76_run0.bind (run (encodedSigns sides) 4 0x6381a186a9858163)) = box208_gram76_run8 := by decide +kernel

private theorem box208_gram76_run : box208_gram70_right.bind (run (encodedSigns sides) 12 0x6381a186a985816386316531603163108095602121307310) = box208_gram76_run8 :=
  run_from_eq (encodedSigns sides) 8 4 0x6381a186a985816386316531603163108095602121307310 box208_gram76_run0_eq (box208_gram76_run8_eq)

private def box208_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram76_run8 0 0 3 5 (-81669243929701) false).map Grid.toRows)
private def box208_gram76_left : Option (Grid 12) := box208_gram76_leftRows.map Grid.ofRows
private theorem box208_gram76_left_eq : splitChild? (encodedSigns sides) box208_gram76_run8 0 0 3 5 (-81669243929701) false = box208_gram76_left := by decide +kernel

private def box208_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram76_run8 0 0 3 5 (-81669243929701) true).map Grid.toRows)
private def box208_gram76_right : Option (Grid 12) := box208_gram76_rightRows.map Grid.ofRows
private theorem box208_gram76_right_eq : splitChild? (encodedSigns sides) box208_gram76_run8 0 0 3 5 (-81669243929701) true = box208_gram76_right := by decide +kernel

private def box208_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram76_left.bind (run (encodedSigns sides) 8 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a89390832163a953985380533281506164516531))).map Grid.toRows)
private def box208_gram77_run0 : Option (Grid 12) := box208_gram77_run0Rows.map Grid.ofRows
private theorem box208_gram77_run0_eq : (box208_gram76_left.bind (run (encodedSigns sides) 8 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a89390832163a953985380533281506164516531)) = box208_gram77_run0 := by decide +kernel

private def box208_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram77_run0.bind (run (encodedSigns sides) 8 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a8939083))).map Grid.toRows)
private def box208_gram77_run8 : Option (Grid 12) := box208_gram77_run8Rows.map Grid.ofRows
private theorem box208_gram77_run8_eq : (box208_gram77_run0.bind (run (encodedSigns sides) 8 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a8939083)) = box208_gram77_run8 := by decide +kernel

private def box208_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram77_run8.bind (run (encodedSigns sides) 8 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281))).map Grid.toRows)
private def box208_gram77_run16 : Option (Grid 12) := box208_gram77_run16Rows.map Grid.ofRows
private theorem box208_gram77_run16_eq : (box208_gram77_run8.bind (run (encodedSigns sides) 8 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281)) = box208_gram77_run16 := by decide +kernel

private def box208_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram77_run16.bind (run (encodedSigns sides) 8 0x2163328173107154216332819450754032104097216332814031))).map Grid.toRows)
private def box208_gram77_run24 : Option (Grid 12) := box208_gram77_run24Rows.map Grid.ofRows
private theorem box208_gram77_run24_eq : (box208_gram77_run16.bind (run (encodedSigns sides) 8 0x2163328173107154216332819450754032104097216332814031)) = box208_gram77_run24 := by decide +kernel

private def box208_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram77_run24.bind (run (encodedSigns sides) 5 0x21633281731071542163))).map Grid.toRows)
private def box208_gram77_run32 : Option (Grid 12) := box208_gram77_run32Rows.map Grid.ofRows
private theorem box208_gram77_run32_eq : (box208_gram77_run24.bind (run (encodedSigns sides) 5 0x21633281731071542163)) = box208_gram77_run32 := by decide +kernel

private theorem box208_gram77_run : box208_gram76_left.bind (run (encodedSigns sides) 37 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a89390832163a953985380533281506164516531) = box208_gram77_run32 :=
  run_from_eq (encodedSigns sides) 8 29 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a89390832163a953985380533281506164516531 box208_gram77_run0_eq (run_from_eq (encodedSigns sides) 8 21 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a8939083 box208_gram77_run8_eq (run_from_eq (encodedSigns sides) 8 13 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281 box208_gram77_run16_eq (run_from_eq (encodedSigns sides) 8 5 0x2163328173107154216332819450754032104097216332814031 box208_gram77_run24_eq (box208_gram77_run32_eq))))

private def box208_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram77_run32 0 0 1 3 (102316704289222) false).map Grid.toRows)
private def box208_gram77_left : Option (Grid 12) := box208_gram77_leftRows.map Grid.ofRows
private theorem box208_gram77_left_eq : splitChild? (encodedSigns sides) box208_gram77_run32 0 0 1 3 (102316704289222) false = box208_gram77_left := by decide +kernel

private def box208_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram77_run32 0 0 1 3 (102316704289222) true).map Grid.toRows)
private def box208_gram77_right : Option (Grid 12) := box208_gram77_rightRows.map Grid.ofRows
private theorem box208_gram77_right_eq : splitChild? (encodedSigns sides) box208_gram77_run32 0 0 1 3 (102316704289222) true = box208_gram77_right := by decide +kernel

private def box208_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram77_left.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310))).map Grid.toRows)
private def box208_gram78_run0 : Option (Grid 12) := box208_gram78_run0Rows.map Grid.ofRows
private theorem box208_gram78_run0_eq : (box208_gram77_left.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310)) = box208_gram78_run0 := by decide +kernel

private def box208_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram78_run0.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a4658381637062))).map Grid.toRows)
private def box208_gram78_run8 : Option (Grid 12) := box208_gram78_run8Rows.map Grid.ofRows
private theorem box208_gram78_run8_eq : (box208_gram78_run0.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a4658381637062)) = box208_gram78_run8 := by decide +kernel

private def box208_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram78_run8.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a79370626381506164517631403175909450))).map Grid.toRows)
private def box208_gram78_run16 : Option (Grid 12) := box208_gram78_run16Rows.map Grid.ofRows
private theorem box208_gram78_run16_eq : (box208_gram78_run8.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a79370626381506164517631403175909450)) = box208_gram78_run16 := by decide +kernel

private def box208_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram78_run16.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a793))).map Grid.toRows)
private def box208_gram78_run24 : Option (Grid 12) := box208_gram78_run24Rows.map Grid.ofRows
private theorem box208_gram78_run24_eq : (box208_gram78_run16.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a793)) = box208_gram78_run24 := by decide +kernel

private def box208_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram78_run24.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a9537062763140317590975094507540))).map Grid.toRows)
private def box208_gram78_run32 : Option (Grid 12) := box208_gram78_run32Rows.map Grid.ofRows
private theorem box208_gram78_run32_eq : (box208_gram78_run24.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793a9537062763140317590975094507540)) = box208_gram78_run32 := by decide +kernel

private def box208_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram78_run32.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793))).map Grid.toRows)
private def box208_gram78_run40 : Option (Grid 12) := box208_gram78_run40Rows.map Grid.ofRows
private theorem box208_gram78_run40_eq : (box208_gram78_run32.bind (run (encodedSigns sides) 8 0xa054a593a973a953a05350417310409773a5a5747154a793)) = box208_gram78_run40 := by decide +kernel

private def box208_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram78_run40.bind (run (encodedSigns sides) 4 0xa054a593a973a953))).map Grid.toRows)
private def box208_gram78_run48 : Option (Grid 12) := box208_gram78_run48Rows.map Grid.ofRows
private theorem box208_gram78_run48_eq : (box208_gram78_run40.bind (run (encodedSigns sides) 4 0xa054a593a973a953)) = box208_gram78_run48 := by decide +kernel

private theorem box208_gram78_run : box208_gram77_left.bind (run (encodedSigns sides) 52 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310) = box208_gram78_run48 :=
  run_from_eq (encodedSigns sides) 8 44 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310 box208_gram78_run0_eq (run_from_eq (encodedSigns sides) 8 36 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a4658381637062 box208_gram78_run8_eq (run_from_eq (encodedSigns sides) 8 28 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a79370626381506164517631403175909450 box208_gram78_run16_eq (run_from_eq (encodedSigns sides) 8 20 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a793 box208_gram78_run24_eq (run_from_eq (encodedSigns sides) 8 12 0xa054a593a973a953a05350417310409773a5a5747154a793a9537062763140317590975094507540 box208_gram78_run32_eq (run_from_eq (encodedSigns sides) 8 4 0xa054a593a973a953a05350417310409773a5a5747154a793 box208_gram78_run40_eq (box208_gram78_run48_eq))))))

def box208_gram78 : Tree 12 := .close 52 0xa054a593a973a953a05350417310409773a5a5747154a793a95370627631403175909750945075407310409743a673a47094a5747154a7937062638150616451763140317590945075407310409743a673a465838163706250616451435176316531603140316310
private theorem box208_gram78_checked : box208_gram78.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram77_left = true :=
  Tree.checkToFrom_close_eq box208_gram78_run (by decide +kernel)

private def box208_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram77_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310))).map Grid.toRows)
private def box208_gram79_run0 : Option (Grid 12) := box208_gram79_run0Rows.map Grid.ofRows
private theorem box208_gram79_run0_eq : (box208_gram77_right.bind (run (encodedSigns sides) 8 0x4321213032104297328621869485928384638163638132813261645143518631653121306310)) = box208_gram79_run0 := by decide +kernel

private def box208_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram79_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381))).map Grid.toRows)
private def box208_gram79_run8 : Option (Grid 12) := box208_gram79_run8Rows.map Grid.ofRows
private theorem box208_gram79_run8_eq : (box208_gram79_run0.bind (run (encodedSigns sides) 8 0x43212130321042973286218694859283846381636381)) = box208_gram79_run8 := by decide +kernel

private def box208_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram79_run8.bind (run (encodedSigns sides) 3 0x432121303210))).map Grid.toRows)
private def box208_gram79_run16 : Option (Grid 12) := box208_gram79_run16Rows.map Grid.ofRows
private theorem box208_gram79_run16_eq : (box208_gram79_run8.bind (run (encodedSigns sides) 3 0x432121303210)) = box208_gram79_run16 := by decide +kernel

private theorem box208_gram79_run : box208_gram77_right.bind (run (encodedSigns sides) 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310) = box208_gram79_run16 :=
  run_from_eq (encodedSigns sides) 8 11 0x4321213032104297328621869485928384638163638132813261645143518631653121306310 box208_gram79_run0_eq (run_from_eq (encodedSigns sides) 8 3 0x43212130321042973286218694859283846381636381 box208_gram79_run8_eq (box208_gram79_run16_eq))

def box208_gram79 : Tree 12 := .close 19 0x4321213032104297328621869485928384638163638132813261645143518631653121306310
private theorem box208_gram79_checked : box208_gram79.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram77_right = true :=
  Tree.checkToFrom_close_eq box208_gram79_run (by decide +kernel)

def box208_gram77 : Tree 12 := .split 37 0x216332817310715421633281945075403210409721633281403175909450321043a673a4a79321633281506164514031321065a843a6a89390832163a953985380533281506164516531 1 3 (102316704289222) box208_gram78 box208_gram79
private theorem box208_gram77_checked : box208_gram77.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram76_left = true :=
  Tree.checkToFrom_split_eq box208_gram77_run box208_gram77_left_eq box208_gram77_right_eq box208_gram78_checked box208_gram79_checked

private def box208_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram76_right.bind (run (encodedSigns sides) 8 0xa79373107154754073a44031759043a6a79390838053506164516583a9534351))).map Grid.toRows)
private def box208_gram80_run0 : Option (Grid 12) := box208_gram80_run0Rows.map Grid.ofRows
private theorem box208_gram80_run0_eq : (box208_gram76_right.bind (run (encodedSigns sides) 8 0xa79373107154754073a44031759043a6a79390838053506164516583a9534351)) = box208_gram80_run0 := by decide +kernel

private def box208_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram80_run0.bind (run (encodedSigns sides) 8 0xa79373107154754073a44031759043a6))).map Grid.toRows)
private def box208_gram80_run8 : Option (Grid 12) := box208_gram80_run8Rows.map Grid.ofRows
private theorem box208_gram80_run8_eq : (box208_gram80_run0.bind (run (encodedSigns sides) 8 0xa79373107154754073a44031759043a6)) = box208_gram80_run8 := by decide +kernel

private theorem box208_gram80_run : box208_gram76_right.bind (run (encodedSigns sides) 16 0xa79373107154754073a44031759043a6a79390838053506164516583a9534351) = box208_gram80_run8 :=
  run_from_eq (encodedSigns sides) 8 8 0xa79373107154754073a44031759043a6a79390838053506164516583a9534351 box208_gram80_run0_eq (box208_gram80_run8_eq)

private def box208_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram80_run8 0 0 1 3 (102316704289222) false).map Grid.toRows)
private def box208_gram80_left : Option (Grid 12) := box208_gram80_leftRows.map Grid.ofRows
private theorem box208_gram80_left_eq : splitChild? (encodedSigns sides) box208_gram80_run8 0 0 1 3 (102316704289222) false = box208_gram80_left := by decide +kernel

private def box208_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram80_run8 0 0 1 3 (102316704289222) true).map Grid.toRows)
private def box208_gram80_right : Option (Grid 12) := box208_gram80_rightRows.map Grid.ofRows
private theorem box208_gram80_right_eq : splitChild? (encodedSigns sides) box208_gram80_run8 0 0 1 3 (102316704289222) true = box208_gram80_right := by decide +kernel

private def box208_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram80_left.bind (run (encodedSigns sides) 8 0xa470a730731073a470a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310))).map Grid.toRows)
private def box208_gram81_run0 : Option (Grid 12) := box208_gram81_run0Rows.map Grid.ofRows
private theorem box208_gram81_run0_eq : (box208_gram80_left.bind (run (encodedSigns sides) 8 0xa470a730731073a470a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310)) = box208_gram81_run0 := by decide +kernel

private def box208_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram81_run0.bind (run (encodedSigns sides) 8 0xa470a730731073a470a4a074a043708287314031731043a673a471a4))).map Grid.toRows)
private def box208_gram81_run8 : Option (Grid 12) := box208_gram81_run8Rows.map Grid.ofRows
private theorem box208_gram81_run8_eq : (box208_gram81_run0.bind (run (encodedSigns sides) 8 0xa470a730731073a470a4a074a043708287314031731043a673a471a4)) = box208_gram81_run8 := by decide +kernel

private def box208_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram81_run8.bind (run (encodedSigns sides) 6 0xa470a730731073a470a4a074))).map Grid.toRows)
private def box208_gram81_run16 : Option (Grid 12) := box208_gram81_run16Rows.map Grid.ofRows
private theorem box208_gram81_run16_eq : (box208_gram81_run8.bind (run (encodedSigns sides) 6 0xa470a730731073a470a4a074)) = box208_gram81_run16 := by decide +kernel

private theorem box208_gram81_run : box208_gram80_left.bind (run (encodedSigns sides) 22 0xa470a730731073a470a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310) = box208_gram81_run16 :=
  run_from_eq (encodedSigns sides) 8 14 0xa470a730731073a470a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310 box208_gram81_run0_eq (run_from_eq (encodedSigns sides) 8 6 0xa470a730731073a470a4a074a043708287314031731043a673a471a4 box208_gram81_run8_eq (box208_gram81_run16_eq))

def box208_gram81 : Tree 12 := .close 22 0xa470a730731073a470a4a074a043708287314031731043a673a471a4a1638153805364514351653150316310
private theorem box208_gram81_checked : box208_gram81.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram80_left = true :=
  Tree.checkToFrom_close_eq box208_gram81_run (by decide +kernel)

private def box208_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram80_right.bind (run (encodedSigns sides) 8 0x7132328132617321213032103286218673a471a4a793a163816363814351863173106310))).map Grid.toRows)
private def box208_gram82_run0 : Option (Grid 12) := box208_gram82_run0Rows.map Grid.ofRows
private theorem box208_gram82_run0_eq : (box208_gram80_right.bind (run (encodedSigns sides) 8 0x7132328132617321213032103286218673a471a4a793a163816363814351863173106310)) = box208_gram82_run0 := by decide +kernel

private def box208_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram82_run0.bind (run (encodedSigns sides) 8 0x7132328132617321213032103286218673a471a4))).map Grid.toRows)
private def box208_gram82_run8 : Option (Grid 12) := box208_gram82_run8Rows.map Grid.ofRows
private theorem box208_gram82_run8_eq : (box208_gram82_run0.bind (run (encodedSigns sides) 8 0x7132328132617321213032103286218673a471a4)) = box208_gram82_run8 := by decide +kernel

private def box208_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram82_run8.bind (run (encodedSigns sides) 2 0x71323281))).map Grid.toRows)
private def box208_gram82_run16 : Option (Grid 12) := box208_gram82_run16Rows.map Grid.ofRows
private theorem box208_gram82_run16_eq : (box208_gram82_run8.bind (run (encodedSigns sides) 2 0x71323281)) = box208_gram82_run16 := by decide +kernel

private theorem box208_gram82_run : box208_gram80_right.bind (run (encodedSigns sides) 18 0x7132328132617321213032103286218673a471a4a793a163816363814351863173106310) = box208_gram82_run16 :=
  run_from_eq (encodedSigns sides) 8 10 0x7132328132617321213032103286218673a471a4a793a163816363814351863173106310 box208_gram82_run0_eq (run_from_eq (encodedSigns sides) 8 2 0x7132328132617321213032103286218673a471a4 box208_gram82_run8_eq (box208_gram82_run16_eq))

def box208_gram82 : Tree 12 := .close 18 0x7132328132617321213032103286218673a471a4a793a163816363814351863173106310
private theorem box208_gram82_checked : box208_gram82.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram80_right = true :=
  Tree.checkToFrom_close_eq box208_gram82_run (by decide +kernel)

def box208_gram80 : Tree 12 := .split 16 0xa79373107154754073a44031759043a6a79390838053506164516583a9534351 1 3 (102316704289222) box208_gram81 box208_gram82
private theorem box208_gram80_checked : box208_gram80.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram76_right = true :=
  Tree.checkToFrom_split_eq box208_gram80_run box208_gram80_left_eq box208_gram80_right_eq box208_gram81_checked box208_gram82_checked

def box208_gram76 : Tree 12 := .split 12 0x6381a186a985816386316531603163108095602121307310 3 5 (-81669243929701) box208_gram77 box208_gram80
private theorem box208_gram76_checked : box208_gram76.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram70_right = true :=
  Tree.checkToFrom_split_eq box208_gram76_run box208_gram76_left_eq box208_gram76_right_eq box208_gram77_checked box208_gram80_checked

def box208_gram70 : Tree 12 := .split 1 0x9853 1 3 (91608252877329) box208_gram71 box208_gram76
theorem box208_gram70_checked : box208_gram70.checkToFrom (encodedSigns sides) (finish box208Bounds) box208_gram62_right = true :=
  Tree.checkToFrom_split_eq box208_gram70_run box208_gram70_left_eq box208_gram70_right_eq box208_gram71_checked box208_gram76_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
