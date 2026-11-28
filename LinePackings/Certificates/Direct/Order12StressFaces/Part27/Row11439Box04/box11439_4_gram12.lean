module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box04.Bounds

/-! # Gram checks for row 11439 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_4_gram12_run : box11439_4_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram2_right

private def box11439_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram2_right 0 0 0 5 (64837470614226) false).map Grid.toRows)
private def box11439_4_gram12_left : Option (Grid 12) := box11439_4_gram12_leftRows.map Grid.ofRows
private theorem box11439_4_gram12_left_eq : splitChild? row11439Orientation.signs box11439_4_gram2_right 0 0 0 5 (64837470614226) false = box11439_4_gram12_left := by decide +kernel

private def box11439_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram2_right 0 0 0 5 (64837470614226) true).map Grid.toRows)
private def box11439_4_gram12_right : Option (Grid 12) := box11439_4_gram12_rightRows.map Grid.ofRows
private theorem box11439_4_gram12_right_eq : splitChild? row11439Orientation.signs box11439_4_gram2_right 0 0 0 5 (64837470614226) true = box11439_4_gram12_right := by decide +kernel

private def box11439_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram12_left.bind (run row11439Orientation.signs 32 0xa583a3528532823185a08150213053205120321085a3a243a043a352a052a27140514321215082307230713051303210a154a183a0735073a75370537032425170515021815021305320512032102130321021505130))).map Grid.toRows)
private def box11439_4_gram13_run0 : Option (Grid 12) := box11439_4_gram13_run0Rows.map Grid.ofRows
private theorem box11439_4_gram13_run0_eq : (box11439_4_gram12_left.bind (run row11439Orientation.signs 32 0xa583a3528532823185a08150213053205120321085a3a243a043a352a052a27140514321215082307230713051303210a154a183a0735073a75370537032425170515021815021305320512032102130321021505130)) = box11439_4_gram13_run0 := by decide +kernel

private def box11439_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram13_run0.bind (run row11439Orientation.signs 11 0xa583a3528532823185a08150213053205120321085a3))).map Grid.toRows)
private def box11439_4_gram13_run32 : Option (Grid 12) := box11439_4_gram13_run32Rows.map Grid.ofRows
private theorem box11439_4_gram13_run32_eq : (box11439_4_gram13_run0.bind (run row11439Orientation.signs 11 0xa583a3528532823185a08150213053205120321085a3)) = box11439_4_gram13_run32 := by decide +kernel

private theorem box11439_4_gram13_run : box11439_4_gram12_left.bind (run row11439Orientation.signs 43 0xa583a3528532823185a08150213053205120321085a3a243a043a352a052a27140514321215082307230713051303210a154a183a0735073a75370537032425170515021815021305320512032102130321021505130) = box11439_4_gram13_run32 :=
  run_from_eq row11439Orientation.signs 32 11 0xa583a3528532823185a08150213053205120321085a3a243a043a352a052a27140514321215082307230713051303210a154a183a0735073a75370537032425170515021815021305320512032102130321021505130 box11439_4_gram13_run0_eq (box11439_4_gram13_run32_eq)

def box11439_4_gram13 : Tree 12 := .close 43 0xa583a3528532823185a08150213053205120321085a3a243a043a352a052a27140514321215082307230713051303210a154a183a0735073a75370537032425170515021815021305320512032102130321021505130
private theorem box11439_4_gram13_checked : box11439_4_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram13_run (by decide +kernel)

private theorem box11439_4_gram14_run : box11439_4_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram12_right

private def box11439_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram12_right 0 0 3 10 (-158702531986861) false).map Grid.toRows)
private def box11439_4_gram14_left : Option (Grid 12) := box11439_4_gram14_leftRows.map Grid.ofRows
private theorem box11439_4_gram14_left_eq : splitChild? row11439Orientation.signs box11439_4_gram12_right 0 0 3 10 (-158702531986861) false = box11439_4_gram14_left := by decide +kernel

private def box11439_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram12_right 0 0 3 10 (-158702531986861) true).map Grid.toRows)
private def box11439_4_gram14_right : Option (Grid 12) := box11439_4_gram14_rightRows.map Grid.ofRows
private theorem box11439_4_gram14_right_eq : splitChild? row11439Orientation.signs box11439_4_gram12_right 0 0 3 10 (-158702531986861) true = box11439_4_gram14_right := by decide +kernel

private def box11439_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram14_left.bind (run row11439Orientation.signs 4 0x6072708387a3a753))).map Grid.toRows)
private def box11439_4_gram15_run0 : Option (Grid 12) := box11439_4_gram15_run0Rows.map Grid.ofRows
private theorem box11439_4_gram15_run0_eq : (box11439_4_gram14_left.bind (run row11439Orientation.signs 4 0x6072708387a3a753)) = box11439_4_gram15_run0 := by decide +kernel

private theorem box11439_4_gram15_run : box11439_4_gram14_left.bind (run row11439Orientation.signs 4 0x6072708387a3a753) = box11439_4_gram15_run0 :=
  box11439_4_gram15_run0_eq

private def box11439_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram15_run0 0 0 3 5 (-60798525004580) false).map Grid.toRows)
private def box11439_4_gram15_left : Option (Grid 12) := box11439_4_gram15_leftRows.map Grid.ofRows
private theorem box11439_4_gram15_left_eq : splitChild? row11439Orientation.signs box11439_4_gram15_run0 0 0 3 5 (-60798525004580) false = box11439_4_gram15_left := by decide +kernel

private def box11439_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram15_run0 0 0 3 5 (-60798525004580) true).map Grid.toRows)
private def box11439_4_gram15_right : Option (Grid 12) := box11439_4_gram15_rightRows.map Grid.ofRows
private theorem box11439_4_gram15_right_eq : splitChild? row11439Orientation.signs box11439_4_gram15_run0 0 0 3 5 (-60798525004580) true = box11439_4_gram15_right := by decide +kernel

private def box11439_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_4_gram16_run0 : Option (Grid 12) := box11439_4_gram16_run0Rows.map Grid.ofRows
private theorem box11439_4_gram16_run0_eq : (box11439_4_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_4_gram16_run0 := by decide +kernel

private theorem box11439_4_gram16_run : box11439_4_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_4_gram16_run0 :=
  box11439_4_gram16_run0_eq

private def box11439_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram16_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11439_4_gram16_left : Option (Grid 12) := box11439_4_gram16_leftRows.map Grid.ofRows
private theorem box11439_4_gram16_left_eq : splitChild? row11439Orientation.signs box11439_4_gram16_run0 0 0 0 5 (88303735957384) false = box11439_4_gram16_left := by decide +kernel

private def box11439_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram16_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11439_4_gram16_right : Option (Grid 12) := box11439_4_gram16_rightRows.map Grid.ofRows
private theorem box11439_4_gram16_right_eq : splitChild? row11439Orientation.signs box11439_4_gram16_run0 0 0 0 5 (88303735957384) true = box11439_4_gram16_right := by decide +kernel

private def box11439_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram16_left.bind (run row11439Orientation.signs 32 0x403143214250403143214250a052a27140314321425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130))).map Grid.toRows)
private def box11439_4_gram17_run0 : Option (Grid 12) := box11439_4_gram17_run0Rows.map Grid.ofRows
private theorem box11439_4_gram17_run0_eq : (box11439_4_gram16_left.bind (run row11439Orientation.signs 32 0x403143214250403143214250a052a27140314321425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130)) = box11439_4_gram17_run0 := by decide +kernel

private theorem box11439_4_gram17_run : box11439_4_gram16_left.bind (run row11439Orientation.signs 32 0x403143214250403143214250a052a27140314321425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130) = box11439_4_gram17_run0 :=
  box11439_4_gram17_run0_eq

private def box11439_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram17_run0 0 0 3 10 (-182168797330019) false).map Grid.toRows)
private def box11439_4_gram17_left : Option (Grid 12) := box11439_4_gram17_leftRows.map Grid.ofRows
private theorem box11439_4_gram17_left_eq : splitChild? row11439Orientation.signs box11439_4_gram17_run0 0 0 3 10 (-182168797330019) false = box11439_4_gram17_left := by decide +kernel

private def box11439_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram17_run0 0 0 3 10 (-182168797330019) true).map Grid.toRows)
private def box11439_4_gram17_right : Option (Grid 12) := box11439_4_gram17_rightRows.map Grid.ofRows
private theorem box11439_4_gram17_right_eq : splitChild? row11439Orientation.signs box11439_4_gram17_run0 0 0 3 10 (-182168797330019) true = box11439_4_gram17_right := by decide +kernel

private def box11439_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram17_left.bind (run row11439Orientation.signs 12 0x703221303210a78360722150a18351837083815087a385a3))).map Grid.toRows)
private def box11439_4_gram18_run0 : Option (Grid 12) := box11439_4_gram18_run0Rows.map Grid.ofRows
private theorem box11439_4_gram18_run0_eq : (box11439_4_gram17_left.bind (run row11439Orientation.signs 12 0x703221303210a78360722150a18351837083815087a385a3)) = box11439_4_gram18_run0 := by decide +kernel

private theorem box11439_4_gram18_run : box11439_4_gram17_left.bind (run row11439Orientation.signs 12 0x703221303210a78360722150a18351837083815087a385a3) = box11439_4_gram18_run0 :=
  box11439_4_gram18_run0_eq

private def box11439_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram18_run0 0 0 3 5 (-82245317542915) false).map Grid.toRows)
private def box11439_4_gram18_left : Option (Grid 12) := box11439_4_gram18_leftRows.map Grid.ofRows
private theorem box11439_4_gram18_left_eq : splitChild? row11439Orientation.signs box11439_4_gram18_run0 0 0 3 5 (-82245317542915) false = box11439_4_gram18_left := by decide +kernel

private def box11439_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram18_run0 0 0 3 5 (-82245317542915) true).map Grid.toRows)
private def box11439_4_gram18_right : Option (Grid 12) := box11439_4_gram18_rightRows.map Grid.ofRows
private theorem box11439_4_gram18_right_eq : splitChild? row11439Orientation.signs box11439_4_gram18_run0 0 0 3 5 (-82245317542915) true = box11439_4_gram18_right := by decide +kernel

private def box11439_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram18_left.bind (run row11439Orientation.signs 3 0x53a885a38530))).map Grid.toRows)
private def box11439_4_gram19_run0 : Option (Grid 12) := box11439_4_gram19_run0Rows.map Grid.ofRows
private theorem box11439_4_gram19_run0_eq : (box11439_4_gram18_left.bind (run row11439Orientation.signs 3 0x53a885a38530)) = box11439_4_gram19_run0 := by decide +kernel

private theorem box11439_4_gram19_run : box11439_4_gram18_left.bind (run row11439Orientation.signs 3 0x53a885a38530) = box11439_4_gram19_run0 :=
  box11439_4_gram19_run0_eq

def box11439_4_gram19 : Tree 12 := .close 3 0x53a885a38530
private theorem box11439_4_gram19_checked : box11439_4_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram19_run (by decide +kernel)

private def box11439_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram18_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a68653658286728732653263a182312150213032105183617276a18150713021306120321082a585a3a75370536172a271215051305120))).map Grid.toRows)
private def box11439_4_gram20_run0 : Option (Grid 12) := box11439_4_gram20_run0Rows.map Grid.ofRows
private theorem box11439_4_gram20_run0_eq : (box11439_4_gram18_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a68653658286728732653263a182312150213032105183617276a18150713021306120321082a585a3a75370536172a271215051305120)) = box11439_4_gram20_run0 := by decide +kernel

private def box11439_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram20_run0.bind (run row11439Orientation.signs 1 0x3182))).map Grid.toRows)
private def box11439_4_gram20_run32 : Option (Grid 12) := box11439_4_gram20_run32Rows.map Grid.ofRows
private theorem box11439_4_gram20_run32_eq : (box11439_4_gram20_run0.bind (run row11439Orientation.signs 1 0x3182)) = box11439_4_gram20_run32 := by decide +kernel

private theorem box11439_4_gram20_run : box11439_4_gram18_right.bind (run row11439Orientation.signs 33 0x3182813282312130321082a68653658286728732653263a182312150213032105183617276a18150713021306120321082a585a3a75370536172a271215051305120) = box11439_4_gram20_run32 :=
  run_from_eq row11439Orientation.signs 32 1 0x3182813282312130321082a68653658286728732653263a182312150213032105183617276a18150713021306120321082a585a3a75370536172a271215051305120 box11439_4_gram20_run0_eq (box11439_4_gram20_run32_eq)

def box11439_4_gram20 : Tree 12 := .close 33 0x3182813282312130321082a68653658286728732653263a182312150213032105183617276a18150713021306120321082a585a3a75370536172a271215051305120
private theorem box11439_4_gram20_checked : box11439_4_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram20_run (by decide +kernel)

def box11439_4_gram18 : Tree 12 := .split 12 0x703221303210a78360722150a18351837083815087a385a3 3 5 (-82245317542915) box11439_4_gram19 box11439_4_gram20
private theorem box11439_4_gram18_checked : box11439_4_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram18_run box11439_4_gram18_left_eq box11439_4_gram18_right_eq box11439_4_gram19_checked box11439_4_gram20_checked

private def box11439_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram17_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043432185a051a042502150a043703240a1432151a0425021303210a043607240a1432142502150a18351837083a04340a1815087a385a3a183a043403143214250))).map Grid.toRows)
private def box11439_4_gram21_run0 : Option (Grid 12) := box11439_4_gram21_run0Rows.map Grid.ofRows
private theorem box11439_4_gram21_run0_eq : (box11439_4_gram17_right.bind (run row11439Orientation.signs 32 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043432185a051a042502150a043703240a1432151a0425021303210a043607240a1432142502150a18351837083a04340a1815087a385a3a183a043403143214250)) = box11439_4_gram21_run0 := by decide +kernel

private def box11439_4_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram21_run0.bind (run row11439Orientation.signs 32 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043))).map Grid.toRows)
private def box11439_4_gram21_run32 : Option (Grid 12) := box11439_4_gram21_run32Rows.map Grid.ofRows
private theorem box11439_4_gram21_run32_eq : (box11439_4_gram21_run0.bind (run row11439Orientation.signs 32 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043)) = box11439_4_gram21_run32 := by decide +kernel

private def box11439_4_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram21_run32.bind (run row11439Orientation.signs 23 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4))).map Grid.toRows)
private def box11439_4_gram21_run64 : Option (Grid 12) := box11439_4_gram21_run64Rows.map Grid.ofRows
private theorem box11439_4_gram21_run64_eq : (box11439_4_gram21_run32.bind (run row11439Orientation.signs 23 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4)) = box11439_4_gram21_run64 := by decide +kernel

private theorem box11439_4_gram21_run : box11439_4_gram17_right.bind (run row11439Orientation.signs 87 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043432185a051a042502150a043703240a1432151a0425021303210a043607240a1432142502150a18351837083a04340a1815087a385a3a183a043403143214250) = box11439_4_gram21_run64 :=
  run_from_eq row11439Orientation.signs 32 55 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043432185a051a042502150a043703240a1432151a0425021303210a043607240a1432142502150a18351837083a04340a1815087a385a3a183a043403143214250 box11439_4_gram21_run0_eq (run_from_eq row11439Orientation.signs 32 23 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043 box11439_4_gram21_run32_eq (box11439_4_gram21_run64_eq))

def box11439_4_gram21 : Tree 12 := .close 87 0x3182813282312130321082a621a586536582823165a051a086502150213063205120321060a882a621a586a463a4658265326432603242a1a0518231432185a051a084504250a150213064205120321082a563a4a04365a2a2414321402185a0215021306420321080738753a043432185a051a042502150a043703240a1432151a0425021303210a043607240a1432142502150a18351837083a04340a1815087a385a3a183a043403143214250
private theorem box11439_4_gram21_checked : box11439_4_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram21_run (by decide +kernel)

def box11439_4_gram17 : Tree 12 := .split 32 0x403143214250403143214250a052a27140314321425021303210a183403143508150213051203210403143502130321040314350213032104031435021505130 3 10 (-182168797330019) box11439_4_gram18 box11439_4_gram21
private theorem box11439_4_gram17_checked : box11439_4_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram17_run box11439_4_gram17_left_eq box11439_4_gram17_right_eq box11439_4_gram18_checked box11439_4_gram21_checked

private def box11439_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18340538150215085305130))).map Grid.toRows)
private def box11439_4_gram22_run0 : Option (Grid 12) := box11439_4_gram22_run0Rows.map Grid.ofRows
private theorem box11439_4_gram22_run0_eq : (box11439_4_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18340538150215085305130)) = box11439_4_gram22_run0 := by decide +kernel

private theorem box11439_4_gram22_run : box11439_4_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18340538150215085305130) = box11439_4_gram22_run0 :=
  box11439_4_gram22_run0_eq

private def box11439_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram22_run0 0 0 3 10 (-182168797330019) false).map Grid.toRows)
private def box11439_4_gram22_left : Option (Grid 12) := box11439_4_gram22_leftRows.map Grid.ofRows
private theorem box11439_4_gram22_left_eq : splitChild? row11439Orientation.signs box11439_4_gram22_run0 0 0 3 10 (-182168797330019) false = box11439_4_gram22_left := by decide +kernel

private def box11439_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram22_run0 0 0 3 10 (-182168797330019) true).map Grid.toRows)
private def box11439_4_gram22_right : Option (Grid 12) := box11439_4_gram22_rightRows.map Grid.ofRows
private theorem box11439_4_gram22_right_eq : splitChild? row11439Orientation.signs box11439_4_gram22_run0 0 0 3 10 (-182168797330019) true = box11439_4_gram22_right := by decide +kernel

private def box11439_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram22_left.bind (run row11439Orientation.signs 4 0x53a8853053a885a3))).map Grid.toRows)
private def box11439_4_gram23_run0 : Option (Grid 12) := box11439_4_gram23_run0Rows.map Grid.ofRows
private theorem box11439_4_gram23_run0_eq : (box11439_4_gram22_left.bind (run row11439Orientation.signs 4 0x53a8853053a885a3)) = box11439_4_gram23_run0 := by decide +kernel

private theorem box11439_4_gram23_run : box11439_4_gram22_left.bind (run row11439Orientation.signs 4 0x53a8853053a885a3) = box11439_4_gram23_run0 :=
  box11439_4_gram23_run0_eq

def box11439_4_gram23 : Tree 12 := .close 4 0x53a8853053a885a3
private theorem box11439_4_gram23_checked : box11439_4_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram23_run (by decide +kernel)

private def box11439_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram22_right.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a2414321425021306420321021a4a043a14240a1a241432182504250824082302130321021a4a043607240a1435042502150a18351837083a05240a1a27140314350815087a385a3a183a073))).map Grid.toRows)
private def box11439_4_gram24_run0 : Option (Grid 12) := box11439_4_gram24_run0Rows.map Grid.ofRows
private theorem box11439_4_gram24_run0_eq : (box11439_4_gram22_right.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a2414321425021306420321021a4a043a14240a1a241432182504250824082302130321021a4a043607240a1435042502150a18351837083a05240a1a27140314350815087a385a3a183a073)) = box11439_4_gram24_run0 := by decide +kernel

private def box11439_4_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram24_run0.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a24143214250213064203210))).map Grid.toRows)
private def box11439_4_gram24_run32 : Option (Grid 12) := box11439_4_gram24_run32Rows.map Grid.ofRows
private theorem box11439_4_gram24_run32_eq : (box11439_4_gram24_run0.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a24143214250213064203210)) = box11439_4_gram24_run32 := by decide +kernel

private def box11439_4_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram24_run32.bind (run row11439Orientation.signs 17 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053))).map Grid.toRows)
private def box11439_4_gram24_run64 : Option (Grid 12) := box11439_4_gram24_run64Rows.map Grid.ofRows
private theorem box11439_4_gram24_run64_eq : (box11439_4_gram24_run32.bind (run row11439Orientation.signs 17 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053)) = box11439_4_gram24_run64 := by decide +kernel

private theorem box11439_4_gram24_run : box11439_4_gram22_right.bind (run row11439Orientation.signs 81 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a2414321425021306420321021a4a043a14240a1a241432182504250824082302130321021a4a043607240a1435042502150a18351837083a05240a1a27140314350815087a385a3a183a073) = box11439_4_gram24_run64 :=
  run_from_eq row11439Orientation.signs 32 49 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a2414321425021306420321021a4a043a14240a1a241432182504250824082302130321021a4a043607240a1435042502150a18351837083a05240a1a27140314350815087a385a3a183a073 box11439_4_gram24_run0_eq (run_from_eq row11439Orientation.signs 32 17 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a24143214250213064203210 box11439_4_gram24_run32_eq (box11439_4_gram24_run64_eq))

def box11439_4_gram24 : Tree 12 := .close 81 0x852082a68652805265a08250852060a882a6805385a086506520531060a886a48053a04364326032432185a084a051a03240213063a421a48073a04364327032a241432142503240214021306420321063a421a440a1a2414321425021306420321021a4a043a14240a1a241432182504250824082302130321021a4a043607240a1435042502150a18351837083a05240a1a27140314350815087a385a3a183a073
private theorem box11439_4_gram24_checked : box11439_4_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram22_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram24_run (by decide +kernel)

def box11439_4_gram22 : Tree 12 := .split 8 0xa052a271a18340538150215085305130 3 10 (-182168797330019) box11439_4_gram23 box11439_4_gram24
private theorem box11439_4_gram22_checked : box11439_4_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram22_run box11439_4_gram22_left_eq box11439_4_gram22_right_eq box11439_4_gram23_checked box11439_4_gram24_checked

def box11439_4_gram16 : Tree 12 := .split 2 0x85a34253 0 5 (88303735957384) box11439_4_gram17 box11439_4_gram22
private theorem box11439_4_gram16_checked : box11439_4_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram16_run box11439_4_gram16_left_eq box11439_4_gram16_right_eq box11439_4_gram17_checked box11439_4_gram22_checked

private def box11439_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram15_right.bind (run row11439Orientation.signs 8 0x2130321053a876a58573a75321505130))).map Grid.toRows)
private def box11439_4_gram25_run0 : Option (Grid 12) := box11439_4_gram25_run0Rows.map Grid.ofRows
private theorem box11439_4_gram25_run0_eq : (box11439_4_gram15_right.bind (run row11439Orientation.signs 8 0x2130321053a876a58573a75321505130)) = box11439_4_gram25_run0 := by decide +kernel

private theorem box11439_4_gram25_run : box11439_4_gram15_right.bind (run row11439Orientation.signs 8 0x2130321053a876a58573a75321505130) = box11439_4_gram25_run0 :=
  box11439_4_gram25_run0_eq

private def box11439_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram25_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11439_4_gram25_left : Option (Grid 12) := box11439_4_gram25_leftRows.map Grid.ofRows
private theorem box11439_4_gram25_left_eq : splitChild? row11439Orientation.signs box11439_4_gram25_run0 0 0 0 5 (88303735957384) false = box11439_4_gram25_left := by decide +kernel

private def box11439_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram25_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11439_4_gram25_right : Option (Grid 12) := box11439_4_gram25_rightRows.map Grid.ofRows
private theorem box11439_4_gram25_right_eq : splitChild? row11439Orientation.signs box11439_4_gram25_run0 0 0 0 5 (88303735957384) true = box11439_4_gram25_right := by decide +kernel

private def box11439_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram25_left.bind (run row11439Orientation.signs 6 0x532032102130325021505130))).map Grid.toRows)
private def box11439_4_gram26_run0 : Option (Grid 12) := box11439_4_gram26_run0Rows.map Grid.ofRows
private theorem box11439_4_gram26_run0_eq : (box11439_4_gram25_left.bind (run row11439Orientation.signs 6 0x532032102130325021505130)) = box11439_4_gram26_run0 := by decide +kernel

private theorem box11439_4_gram26_run : box11439_4_gram25_left.bind (run row11439Orientation.signs 6 0x532032102130325021505130) = box11439_4_gram26_run0 :=
  box11439_4_gram26_run0_eq

def box11439_4_gram26 : Tree 12 := .close 6 0x532032102130325021505130
private theorem box11439_4_gram26_checked : box11439_4_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram26_run (by decide +kernel)

private def box11439_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram25_right.bind (run row11439Orientation.signs 32 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172a0527132a271432184a02130321080734253a143a043a0527032a2714031432121303210a1834253432181704350425021306120321070324051325021505130))).map Grid.toRows)
private def box11439_4_gram27_run0 : Option (Grid 12) := box11439_4_gram27_run0Rows.map Grid.ofRows
private theorem box11439_4_gram27_run0_eq : (box11439_4_gram25_right.bind (run row11439Orientation.signs 32 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172a0527132a271432184a02130321080734253a143a043a0527032a2714031432121303210a1834253432181704350425021306120321070324051325021505130)) = box11439_4_gram27_run0 := by decide +kernel

private def box11439_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram27_run0.bind (run row11439Orientation.signs 32 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172))).map Grid.toRows)
private def box11439_4_gram27_run32 : Option (Grid 12) := box11439_4_gram27_run32Rows.map Grid.ofRows
private theorem box11439_4_gram27_run32_eq : (box11439_4_gram27_run0.bind (run row11439Orientation.signs 32 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172)) = box11439_4_gram27_run32 := by decide +kernel

private def box11439_4_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram27_run32.bind (run row11439Orientation.signs 18 0x80212180825081302130321082a621838653658250828052852082a686538532823182a6))).map Grid.toRows)
private def box11439_4_gram27_run64 : Option (Grid 12) := box11439_4_gram27_run64Rows.map Grid.ofRows
private theorem box11439_4_gram27_run64_eq : (box11439_4_gram27_run32.bind (run row11439Orientation.signs 18 0x80212180825081302130321082a621838653658250828052852082a686538532823182a6)) = box11439_4_gram27_run64 := by decide +kernel

private theorem box11439_4_gram27_run : box11439_4_gram25_right.bind (run row11439Orientation.signs 82 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172a0527132a271432184a02130321080734253a143a043a0527032a2714031432121303210a1834253432181704350425021306120321070324051325021505130) = box11439_4_gram27_run64 :=
  run_from_eq row11439Orientation.signs 32 50 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172a0527132a271432184a02130321080734253a143a043a0527032a2714031432121303210a1834253432181704350425021306120321070324051325021505130 box11439_4_gram27_run0_eq (run_from_eq row11439Orientation.signs 32 18 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172 box11439_4_gram27_run32_eq (box11439_4_gram27_run64_eq))

def box11439_4_gram27 : Tree 12 := .close 82 0x80212180825081302130321082a621838653658250828052852082a686538532823182a68653817282a663a487538653643285a063a5a043645265326571a271321063a4425340536172a142713276a143212130642051203210a1834253405381436172a0527132a271432184a02130321080734253a143a043a0527032a2714031432121303210a1834253432181704350425021306120321070324051325021505130
private theorem box11439_4_gram27_checked : box11439_4_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram27_run (by decide +kernel)

def box11439_4_gram25 : Tree 12 := .split 8 0x2130321053a876a58573a75321505130 0 5 (88303735957384) box11439_4_gram26 box11439_4_gram27
private theorem box11439_4_gram25_checked : box11439_4_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram25_run box11439_4_gram25_left_eq box11439_4_gram25_right_eq box11439_4_gram26_checked box11439_4_gram27_checked

def box11439_4_gram15 : Tree 12 := .split 4 0x6072708387a3a753 3 5 (-60798525004580) box11439_4_gram16 box11439_4_gram25
private theorem box11439_4_gram15_checked : box11439_4_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram15_run box11439_4_gram15_left_eq box11439_4_gram15_right_eq box11439_4_gram16_checked box11439_4_gram25_checked

private theorem box11439_4_gram28_run : box11439_4_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_4_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_4_gram14_right

private def box11439_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram14_right 0 0 3 5 (-60798525004580) false).map Grid.toRows)
private def box11439_4_gram28_left : Option (Grid 12) := box11439_4_gram28_leftRows.map Grid.ofRows
private theorem box11439_4_gram28_left_eq : splitChild? row11439Orientation.signs box11439_4_gram14_right 0 0 3 5 (-60798525004580) false = box11439_4_gram28_left := by decide +kernel

private def box11439_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram14_right 0 0 3 5 (-60798525004580) true).map Grid.toRows)
private def box11439_4_gram28_right : Option (Grid 12) := box11439_4_gram28_rightRows.map Grid.ofRows
private theorem box11439_4_gram28_right_eq : splitChild? row11439Orientation.signs box11439_4_gram14_right 0 0 3 5 (-60798525004580) true = box11439_4_gram28_right := by decide +kernel

private def box11439_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram28_left.bind (run row11439Orientation.signs 14 0x40314350a07340314350708387534031435085a3a753425340314350))).map Grid.toRows)
private def box11439_4_gram29_run0 : Option (Grid 12) := box11439_4_gram29_run0Rows.map Grid.ofRows
private theorem box11439_4_gram29_run0_eq : (box11439_4_gram28_left.bind (run row11439Orientation.signs 14 0x40314350a07340314350708387534031435085a3a753425340314350)) = box11439_4_gram29_run0 := by decide +kernel

private theorem box11439_4_gram29_run : box11439_4_gram28_left.bind (run row11439Orientation.signs 14 0x40314350a07340314350708387534031435085a3a753425340314350) = box11439_4_gram29_run0 :=
  box11439_4_gram29_run0_eq

private def box11439_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram29_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11439_4_gram29_left : Option (Grid 12) := box11439_4_gram29_leftRows.map Grid.ofRows
private theorem box11439_4_gram29_left_eq : splitChild? row11439Orientation.signs box11439_4_gram29_run0 0 0 0 5 (88303735957384) false = box11439_4_gram29_left := by decide +kernel

private def box11439_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram29_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11439_4_gram29_right : Option (Grid 12) := box11439_4_gram29_rightRows.map Grid.ofRows
private theorem box11439_4_gram29_right_eq : splitChild? row11439Orientation.signs box11439_4_gram29_run0 0 0 0 5 (88303735957384) true = box11439_4_gram29_right := by decide +kernel

private def box11439_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram29_left.bind (run row11439Orientation.signs 32 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152a052a27140314321a78042508150a152a0527032a271403143214250213051203210a18340314350815021305120321040314350213032104031435021505130))).map Grid.toRows)
private def box11439_4_gram30_run0 : Option (Grid 12) := box11439_4_gram30_run0Rows.map Grid.ofRows
private theorem box11439_4_gram30_run0_eq : (box11439_4_gram29_left.bind (run row11439Orientation.signs 32 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152a052a27140314321a78042508150a152a0527032a271403143214250213051203210a18340314350815021305120321040314350213032104031435021505130)) = box11439_4_gram30_run0 := by decide +kernel

private def box11439_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram30_run0.bind (run row11439Orientation.signs 32 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152))).map Grid.toRows)
private def box11439_4_gram30_run32 : Option (Grid 12) := box11439_4_gram30_run32Rows.map Grid.ofRows
private theorem box11439_4_gram30_run32_eq : (box11439_4_gram30_run0.bind (run row11439Orientation.signs 32 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152)) = box11439_4_gram30_run32 := by decide +kernel

private def box11439_4_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram30_run32.bind (run row11439Orientation.signs 12 0xa421a450a1302130321021a5a04342a140a1a2514251a241))).map Grid.toRows)
private def box11439_4_gram30_run64 : Option (Grid 12) := box11439_4_gram30_run64Rows.map Grid.ofRows
private theorem box11439_4_gram30_run64_eq : (box11439_4_gram30_run32.bind (run row11439Orientation.signs 12 0xa421a450a1302130321021a5a04342a140a1a2514251a241)) = box11439_4_gram30_run64 := by decide +kernel

private theorem box11439_4_gram30_run : box11439_4_gram29_left.bind (run row11439Orientation.signs 76 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152a052a27140314321a78042508150a152a0527032a271403143214250213051203210a18340314350815021305120321040314350213032104031435021505130) = box11439_4_gram30_run64 :=
  run_from_eq row11439Orientation.signs 32 44 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152a052a27140314321a78042508150a152a0527032a271403143214250213051203210a18340314350815021305120321040314350213032104031435021505130 box11439_4_gram30_run0_eq (run_from_eq row11439Orientation.signs 32 12 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152 box11439_4_gram30_run32_eq (box11439_4_gram30_run64_eq))

def box11439_4_gram30 : Tree 12 := .close 76 0xa421a450a1302130321021a5a04342a140a1a2514251a241432151a0a4504250a1502150a1305120a04340a1432151a042502150a1835183a043a15240a1a271432185a0a78042508150213051203210a1835183a043a152a052a27140314321a78042508150a152a0527032a271403143214250213051203210a18340314350815021305120321040314350213032104031435021505130
private theorem box11439_4_gram30_checked : box11439_4_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram30_run (by decide +kernel)

private def box11439_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram29_right.bind (run row11439Orientation.signs 15 0xa073a780a052a271a24142502150a1835183705340534031435081505130))).map Grid.toRows)
private def box11439_4_gram31_run0 : Option (Grid 12) := box11439_4_gram31_run0Rows.map Grid.ofRows
private theorem box11439_4_gram31_run0_eq : (box11439_4_gram29_right.bind (run row11439Orientation.signs 15 0xa073a780a052a271a24142502150a1835183705340534031435081505130)) = box11439_4_gram31_run0 := by decide +kernel

private theorem box11439_4_gram31_run : box11439_4_gram29_right.bind (run row11439Orientation.signs 15 0xa073a780a052a271a24142502150a1835183705340534031435081505130) = box11439_4_gram31_run0 :=
  box11439_4_gram31_run0_eq

private def box11439_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram31_run0 0 0 3 10 (-135236266643703) false).map Grid.toRows)
private def box11439_4_gram31_left : Option (Grid 12) := box11439_4_gram31_leftRows.map Grid.ofRows
private theorem box11439_4_gram31_left_eq : splitChild? row11439Orientation.signs box11439_4_gram31_run0 0 0 3 10 (-135236266643703) false = box11439_4_gram31_left := by decide +kernel

private def box11439_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram31_run0 0 0 3 10 (-135236266643703) true).map Grid.toRows)
private def box11439_4_gram31_right : Option (Grid 12) := box11439_4_gram31_rightRows.map Grid.ofRows
private theorem box11439_4_gram31_right_eq : splitChild? row11439Orientation.signs box11439_4_gram31_run0 0 0 3 10 (-135236266643703) true = box11439_4_gram31_right := by decide +kernel

private def box11439_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram31_left.bind (run row11439Orientation.signs 25 0xa430432042534053a04340a1324143a0a1304320a04340a14350a183a073a05240a1a271a780815087a385a3a183a073a753))).map Grid.toRows)
private def box11439_4_gram32_run0 : Option (Grid 12) := box11439_4_gram32_run0Rows.map Grid.ofRows
private theorem box11439_4_gram32_run0_eq : (box11439_4_gram31_left.bind (run row11439Orientation.signs 25 0xa430432042534053a04340a1324143a0a1304320a04340a14350a183a073a05240a1a271a780815087a385a3a183a073a753)) = box11439_4_gram32_run0 := by decide +kernel

private theorem box11439_4_gram32_run : box11439_4_gram31_left.bind (run row11439Orientation.signs 25 0xa430432042534053a04340a1324143a0a1304320a04340a14350a183a073a05240a1a271a780815087a385a3a183a073a753) = box11439_4_gram32_run0 :=
  box11439_4_gram32_run0_eq

def box11439_4_gram32 : Tree 12 := .close 25 0xa430432042534053a04340a1324143a0a1304320a04340a14350a183a073a05240a1a271a780815087a385a3a183a073a753
private theorem box11439_4_gram32_checked : box11439_4_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram32_run (by decide +kernel)

private def box11439_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram31_right.bind (run row11439Orientation.signs 10 0x71a0a180817087a370a3a073a753a052a271a130))).map Grid.toRows)
private def box11439_4_gram33_run0 : Option (Grid 12) := box11439_4_gram33_run0Rows.map Grid.ofRows
private theorem box11439_4_gram33_run0_eq : (box11439_4_gram31_right.bind (run row11439Orientation.signs 10 0x71a0a180817087a370a3a073a753a052a271a130)) = box11439_4_gram33_run0 := by decide +kernel

private theorem box11439_4_gram33_run : box11439_4_gram31_right.bind (run row11439Orientation.signs 10 0x71a0a180817087a370a3a073a753a052a271a130) = box11439_4_gram33_run0 :=
  box11439_4_gram33_run0_eq

def box11439_4_gram33 : Tree 12 := .close 10 0x71a0a180817087a370a3a073a753a052a271a130
private theorem box11439_4_gram33_checked : box11439_4_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram33_run (by decide +kernel)

def box11439_4_gram31 : Tree 12 := .split 15 0xa073a780a052a271a24142502150a1835183705340534031435081505130 3 10 (-135236266643703) box11439_4_gram32 box11439_4_gram33
private theorem box11439_4_gram31_checked : box11439_4_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram31_run box11439_4_gram31_left_eq box11439_4_gram31_right_eq box11439_4_gram32_checked box11439_4_gram33_checked

def box11439_4_gram29 : Tree 12 := .split 14 0x40314350a07340314350708387534031435085a3a753425340314350 0 5 (88303735957384) box11439_4_gram30 box11439_4_gram31
private theorem box11439_4_gram29_checked : box11439_4_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box11439_4_gram29_run box11439_4_gram29_left_eq box11439_4_gram29_right_eq box11439_4_gram30_checked box11439_4_gram31_checked

private def box11439_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram28_right.bind (run row11439Orientation.signs 8 0x2130512032102130321085a321505130))).map Grid.toRows)
private def box11439_4_gram34_run0 : Option (Grid 12) := box11439_4_gram34_run0Rows.map Grid.ofRows
private theorem box11439_4_gram34_run0_eq : (box11439_4_gram28_right.bind (run row11439Orientation.signs 8 0x2130512032102130321085a321505130)) = box11439_4_gram34_run0 := by decide +kernel

private theorem box11439_4_gram34_run : box11439_4_gram28_right.bind (run row11439Orientation.signs 8 0x2130512032102130321085a321505130) = box11439_4_gram34_run0 :=
  box11439_4_gram34_run0_eq

private def box11439_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram34_run0 0 0 0 5 (88303735957384) false).map Grid.toRows)
private def box11439_4_gram34_left : Option (Grid 12) := box11439_4_gram34_leftRows.map Grid.ofRows
private theorem box11439_4_gram34_left_eq : splitChild? row11439Orientation.signs box11439_4_gram34_run0 0 0 0 5 (88303735957384) false = box11439_4_gram34_left := by decide +kernel

private def box11439_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_4_gram34_run0 0 0 0 5 (88303735957384) true).map Grid.toRows)
private def box11439_4_gram34_right : Option (Grid 12) := box11439_4_gram34_rightRows.map Grid.ofRows
private theorem box11439_4_gram34_right_eq : splitChild? row11439Orientation.signs box11439_4_gram34_run0 0 0 0 5 (88303735957384) true = box11439_4_gram34_right := by decide +kernel

private def box11439_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram34_left.bind (run row11439Orientation.signs 10 0xa352a24153203210a18342518150215051305120))).map Grid.toRows)
private def box11439_4_gram35_run0 : Option (Grid 12) := box11439_4_gram35_run0Rows.map Grid.ofRows
private theorem box11439_4_gram35_run0_eq : (box11439_4_gram34_left.bind (run row11439Orientation.signs 10 0xa352a24153203210a18342518150215051305120)) = box11439_4_gram35_run0 := by decide +kernel

private theorem box11439_4_gram35_run : box11439_4_gram34_left.bind (run row11439Orientation.signs 10 0xa352a24153203210a18342518150215051305120) = box11439_4_gram35_run0 :=
  box11439_4_gram35_run0_eq

def box11439_4_gram35 : Tree 12 := .close 10 0xa352a24153203210a18342518150215051305120
private theorem box11439_4_gram35_checked : box11439_4_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box11439_4_gram35_run (by decide +kernel)

private def box11439_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram34_right.bind (run row11439Orientation.signs 32 0x52a1a241a13021305120321021a4a043a14242a140a1a241a421432151a0a150a1304253a053a043a352a152a052403143212130512032104253a2434321425021303210a1834051815021505130))).map Grid.toRows)
private def box11439_4_gram36_run0 : Option (Grid 12) := box11439_4_gram36_run0Rows.map Grid.ofRows
private theorem box11439_4_gram36_run0_eq : (box11439_4_gram34_right.bind (run row11439Orientation.signs 32 0x52a1a241a13021305120321021a4a043a14242a140a1a241a421432151a0a150a1304253a053a043a352a152a052403143212130512032104253a2434321425021303210a1834051815021505130)) = box11439_4_gram36_run0 := by decide +kernel

private def box11439_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_4_gram36_run0.bind (run row11439Orientation.signs 7 0x52a1a241a13021305120321021a4))).map Grid.toRows)
private def box11439_4_gram36_run32 : Option (Grid 12) := box11439_4_gram36_run32Rows.map Grid.ofRows
private theorem box11439_4_gram36_run32_eq : (box11439_4_gram36_run0.bind (run row11439Orientation.signs 7 0x52a1a241a13021305120321021a4)) = box11439_4_gram36_run32 := by decide +kernel

private theorem box11439_4_gram36_run : box11439_4_gram34_right.bind (run row11439Orientation.signs 39 0x52a1a241a13021305120321021a4a043a14242a140a1a241a421432151a0a150a1304253a053a043a352a152a052403143212130512032104253a2434321425021303210a1834051815021505130) = box11439_4_gram36_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0x52a1a241a13021305120321021a4a043a14242a140a1a241a421432151a0a150a1304253a053a043a352a152a052403143212130512032104253a2434321425021303210a1834051815021505130 box11439_4_gram36_run0_eq (box11439_4_gram36_run32_eq)

def box11439_4_gram36 : Tree 12 := .close 39 0x52a1a241a13021305120321021a4a043a14242a140a1a241a421432151a0a150a1304253a053a043a352a152a052403143212130512032104253a2434321425021303210a1834051815021505130
private theorem box11439_4_gram36_checked : box11439_4_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box11439_4_gram36_run (by decide +kernel)

def box11439_4_gram34 : Tree 12 := .split 8 0x2130512032102130321085a321505130 0 5 (88303735957384) box11439_4_gram35 box11439_4_gram36
private theorem box11439_4_gram34_checked : box11439_4_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram28_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram34_run box11439_4_gram34_left_eq box11439_4_gram34_right_eq box11439_4_gram35_checked box11439_4_gram36_checked

def box11439_4_gram28 : Tree 12 := .split 0 0x0 3 5 (-60798525004580) box11439_4_gram29 box11439_4_gram34
private theorem box11439_4_gram28_checked : box11439_4_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram28_run box11439_4_gram28_left_eq box11439_4_gram28_right_eq box11439_4_gram29_checked box11439_4_gram34_checked

def box11439_4_gram14 : Tree 12 := .split 0 0x0 3 10 (-158702531986861) box11439_4_gram15 box11439_4_gram28
private theorem box11439_4_gram14_checked : box11439_4_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram14_run box11439_4_gram14_left_eq box11439_4_gram14_right_eq box11439_4_gram15_checked box11439_4_gram28_checked

def box11439_4_gram12 : Tree 12 := .split 0 0x0 0 5 (64837470614226) box11439_4_gram13 box11439_4_gram14
theorem box11439_4_gram12_checked : box11439_4_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_4_gram12_run box11439_4_gram12_left_eq box11439_4_gram12_right_eq box11439_4_gram13_checked box11439_4_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
