module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box05.Bounds

/-! # Gram checks for row 11439 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_5_gram14_run : box11439_5_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram12_right

private def box11439_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram12_right 0 0 3 10 (-159249262494504) false).map Grid.toRows)
private def box11439_5_gram14_left : Option (Grid 12) := box11439_5_gram14_leftRows.map Grid.ofRows
private theorem box11439_5_gram14_left_eq : splitChild? row11439Orientation.signs box11439_5_gram12_right 0 0 3 10 (-159249262494504) false = box11439_5_gram14_left := by decide +kernel

private def box11439_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram12_right 0 0 3 10 (-159249262494504) true).map Grid.toRows)
private def box11439_5_gram14_right : Option (Grid 12) := box11439_5_gram14_rightRows.map Grid.ofRows
private theorem box11439_5_gram14_right_eq : splitChild? row11439Orientation.signs box11439_5_gram12_right 0 0 3 10 (-159249262494504) true = box11439_5_gram14_right := by decide +kernel

private def box11439_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753))).map Grid.toRows)
private def box11439_5_gram15_run0 : Option (Grid 12) := box11439_5_gram15_run0Rows.map Grid.ofRows
private theorem box11439_5_gram15_run0_eq : (box11439_5_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753)) = box11439_5_gram15_run0 := by decide +kernel

private theorem box11439_5_gram15_run : box11439_5_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753) = box11439_5_gram15_run0 :=
  box11439_5_gram15_run0_eq

private def box11439_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram15_run0 0 0 3 5 (-61260152432203) false).map Grid.toRows)
private def box11439_5_gram15_left : Option (Grid 12) := box11439_5_gram15_leftRows.map Grid.ofRows
private theorem box11439_5_gram15_left_eq : splitChild? row11439Orientation.signs box11439_5_gram15_run0 0 0 3 5 (-61260152432203) false = box11439_5_gram15_left := by decide +kernel

private def box11439_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram15_run0 0 0 3 5 (-61260152432203) true).map Grid.toRows)
private def box11439_5_gram15_right : Option (Grid 12) := box11439_5_gram15_rightRows.map Grid.ofRows
private theorem box11439_5_gram15_right_eq : splitChild? row11439Orientation.signs box11439_5_gram15_run0 0 0 3 5 (-61260152432203) true = box11439_5_gram15_right := by decide +kernel

private def box11439_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_5_gram16_run0 : Option (Grid 12) := box11439_5_gram16_run0Rows.map Grid.ofRows
private theorem box11439_5_gram16_run0_eq : (box11439_5_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_5_gram16_run0 := by decide +kernel

private theorem box11439_5_gram16_run : box11439_5_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_5_gram16_run0 :=
  box11439_5_gram16_run0_eq

private def box11439_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram16_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11439_5_gram16_left : Option (Grid 12) := box11439_5_gram16_leftRows.map Grid.ofRows
private theorem box11439_5_gram16_left_eq : splitChild? row11439Orientation.signs box11439_5_gram16_run0 0 0 0 5 (89116408366095) false = box11439_5_gram16_left := by decide +kernel

private def box11439_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram16_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11439_5_gram16_right : Option (Grid 12) := box11439_5_gram16_rightRows.map Grid.ofRows
private theorem box11439_5_gram16_right_eq : splitChild? row11439Orientation.signs box11439_5_gram16_run0 0 0 0 5 (89116408366095) true = box11439_5_gram16_right := by decide +kernel

private def box11439_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram16_left.bind (run row11439Orientation.signs 15 0x81505120a0527032a27143502130321021303210a1834031815021505130))).map Grid.toRows)
private def box11439_5_gram17_run0 : Option (Grid 12) := box11439_5_gram17_run0Rows.map Grid.ofRows
private theorem box11439_5_gram17_run0_eq : (box11439_5_gram16_left.bind (run row11439Orientation.signs 15 0x81505120a0527032a27143502130321021303210a1834031815021505130)) = box11439_5_gram17_run0 := by decide +kernel

private theorem box11439_5_gram17_run : box11439_5_gram16_left.bind (run row11439Orientation.signs 15 0x81505120a0527032a27143502130321021303210a1834031815021505130) = box11439_5_gram17_run0 :=
  box11439_5_gram17_run0_eq

private def box11439_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram17_run0 0 0 3 10 (-182626880537307) false).map Grid.toRows)
private def box11439_5_gram17_left : Option (Grid 12) := box11439_5_gram17_leftRows.map Grid.ofRows
private theorem box11439_5_gram17_left_eq : splitChild? row11439Orientation.signs box11439_5_gram17_run0 0 0 3 10 (-182626880537307) false = box11439_5_gram17_left := by decide +kernel

private def box11439_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram17_run0 0 0 3 10 (-182626880537307) true).map Grid.toRows)
private def box11439_5_gram17_right : Option (Grid 12) := box11439_5_gram17_rightRows.map Grid.ofRows
private theorem box11439_5_gram17_right_eq : splitChild? row11439Orientation.signs box11439_5_gram17_run0 0 0 3 10 (-182626880537307) true = box11439_5_gram17_right := by decide +kernel

private def box11439_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram17_left.bind (run row11439Orientation.signs 15 0x8073703240a121303210a07360722150a18351837083815087a385a3a753))).map Grid.toRows)
private def box11439_5_gram18_run0 : Option (Grid 12) := box11439_5_gram18_run0Rows.map Grid.ofRows
private theorem box11439_5_gram18_run0_eq : (box11439_5_gram17_left.bind (run row11439Orientation.signs 15 0x8073703240a121303210a07360722150a18351837083815087a385a3a753)) = box11439_5_gram18_run0 := by decide +kernel

private theorem box11439_5_gram18_run : box11439_5_gram17_left.bind (run row11439Orientation.signs 15 0x8073703240a121303210a07360722150a18351837083815087a385a3a753) = box11439_5_gram18_run0 :=
  box11439_5_gram18_run0_eq

private def box11439_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram18_run0 0 0 3 5 (-82398451529462) false).map Grid.toRows)
private def box11439_5_gram18_left : Option (Grid 12) := box11439_5_gram18_leftRows.map Grid.ofRows
private theorem box11439_5_gram18_left_eq : splitChild? row11439Orientation.signs box11439_5_gram18_run0 0 0 3 5 (-82398451529462) false = box11439_5_gram18_left := by decide +kernel

private def box11439_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram18_run0 0 0 3 5 (-82398451529462) true).map Grid.toRows)
private def box11439_5_gram18_right : Option (Grid 12) := box11439_5_gram18_rightRows.map Grid.ofRows
private theorem box11439_5_gram18_right_eq : splitChild? row11439Orientation.signs box11439_5_gram18_run0 0 0 3 5 (-82398451529462) true = box11439_5_gram18_right := by decide +kernel

private def box11439_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram18_left.bind (run row11439Orientation.signs 2 0x53a88530))).map Grid.toRows)
private def box11439_5_gram19_run0 : Option (Grid 12) := box11439_5_gram19_run0Rows.map Grid.ofRows
private theorem box11439_5_gram19_run0_eq : (box11439_5_gram18_left.bind (run row11439Orientation.signs 2 0x53a88530)) = box11439_5_gram19_run0 := by decide +kernel

private theorem box11439_5_gram19_run : box11439_5_gram18_left.bind (run row11439Orientation.signs 2 0x53a88530) = box11439_5_gram19_run0 :=
  box11439_5_gram19_run0_eq

def box11439_5_gram19 : Tree 12 := .close 2 0x53a88530
private theorem box11439_5_gram19_checked : box11439_5_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram19_run (by decide +kernel)

private def box11439_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram18_right.bind (run row11439Orientation.signs 32 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130321082a6518342539143867261728732713276a18231432181502150713021306120321082a585a35183a753425370536172a271432142502150513051203210))).map Grid.toRows)
private def box11439_5_gram20_run0 : Option (Grid 12) := box11439_5_gram20_run0Rows.map Grid.ofRows
private theorem box11439_5_gram20_run0_eq : (box11439_5_gram18_right.bind (run row11439Orientation.signs 32 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130321082a6518342539143867261728732713276a18231432181502150713021306120321082a585a35183a753425370536172a271432142502150513051203210)) = box11439_5_gram20_run0 := by decide +kernel

private def box11439_5_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram20_run0.bind (run row11439Orientation.signs 27 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130))).map Grid.toRows)
private def box11439_5_gram20_run32 : Option (Grid 12) := box11439_5_gram20_run32Rows.map Grid.ofRows
private theorem box11439_5_gram20_run32_eq : (box11439_5_gram20_run0.bind (run row11439Orientation.signs 27 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130)) = box11439_5_gram20_run32 := by decide +kernel

private theorem box11439_5_gram20_run : box11439_5_gram18_right.bind (run row11439Orientation.signs 59 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130321082a6518342539143867261728732713276a18231432181502150713021306120321082a585a35183a753425370536172a271432142502150513051203210) = box11439_5_gram20_run32 :=
  run_from_eq row11439Orientation.signs 32 27 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130321082a6518342539143867261728732713276a18231432181502150713021306120321082a585a35183a753425370536172a271432142502150513051203210 box11439_5_gram20_run0_eq (box11439_5_gram20_run32_eq)

def box11439_5_gram20 : Tree 12 := .close 59 0x21544293926396539543938263828632953282312130321092b682a6b27663a56385865392436582653263a192418231432121502130321082a6518342539143867261728732713276a18231432181502150713021306120321082a585a35183a753425370536172a271432142502150513051203210
private theorem box11439_5_gram20_checked : box11439_5_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram20_run (by decide +kernel)

def box11439_5_gram18 : Tree 12 := .split 15 0x8073703240a121303210a07360722150a18351837083815087a385a3a753 3 5 (-82398451529462) box11439_5_gram19 box11439_5_gram20
private theorem box11439_5_gram18_checked : box11439_5_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram18_run box11439_5_gram18_left_eq box11439_5_gram18_right_eq box11439_5_gram19_checked box11439_5_gram20_checked

private def box11439_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram17_right.bind (run row11439Orientation.signs 32 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a043703240a1a271432151a04250a150215021303210a04340a1432151a0425021303210a04340a1432142502150a1835183a05240a1a2714031815085a3a183a073a753))).map Grid.toRows)
private def box11439_5_gram21_run0 : Option (Grid 12) := box11439_5_gram21_run0Rows.map Grid.ofRows
private theorem box11439_5_gram21_run0_eq : (box11439_5_gram17_right.bind (run row11439Orientation.signs 32 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a043703240a1a271432151a04250a150215021303210a04340a1432151a0425021303210a04340a1432142502150a1835183a05240a1a2714031815085a3a183a073a753)) = box11439_5_gram21_run0 := by decide +kernel

private def box11439_5_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram21_run0.bind (run row11439Orientation.signs 32 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a0437032))).map Grid.toRows)
private def box11439_5_gram21_run32 : Option (Grid 12) := box11439_5_gram21_run32Rows.map Grid.ofRows
private theorem box11439_5_gram21_run32_eq : (box11439_5_gram21_run0.bind (run row11439Orientation.signs 32 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a0437032)) = box11439_5_gram21_run32 := by decide +kernel

private def box11439_5_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram21_run32.bind (run row11439Orientation.signs 32 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150))).map Grid.toRows)
private def box11439_5_gram21_run64 : Option (Grid 12) := box11439_5_gram21_run64Rows.map Grid.ofRows
private theorem box11439_5_gram21_run64_eq : (box11439_5_gram21_run32.bind (run row11439Orientation.signs 32 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150)) = box11439_5_gram21_run64 := by decide +kernel

private def box11439_5_gram21_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram21_run64.bind (run row11439Orientation.signs 12 0x87327281872121502130321082a621a5875386a287328132))).map Grid.toRows)
private def box11439_5_gram21_run96 : Option (Grid 12) := box11439_5_gram21_run96Rows.map Grid.ofRows
private theorem box11439_5_gram21_run96_eq : (box11439_5_gram21_run64.bind (run row11439Orientation.signs 12 0x87327281872121502130321082a621a5875386a287328132)) = box11439_5_gram21_run96 := by decide +kernel

private theorem box11439_5_gram21_run : box11439_5_gram17_right.bind (run row11439Orientation.signs 108 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a043703240a1a271432151a04250a150215021303210a04340a1432151a0425021303210a04340a1432142502150a1835183a05240a1a2714031815085a3a183a073a753) = box11439_5_gram21_run96 :=
  run_from_eq row11439Orientation.signs 32 76 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a043703240a1a271432151a04250a150215021303210a04340a1432151a0425021303210a04340a1432142502150a1835183a05240a1a2714031815085a3a183a073a753 box11439_5_gram21_run0_eq (run_from_eq row11439Orientation.signs 32 44 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a0437032 box11439_5_gram21_run32_eq (run_from_eq row11439Orientation.signs 32 12 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150 box11439_5_gram21_run64_eq (box11439_5_gram21_run96_eq)))

def box11439_5_gram21 : Tree 12 := .close 108 0x87327281872121502130321082a621a5875386a2873281327132a25185a051a086505120321060a882a68653658265326032a0518231215021305120321086a463a465a2a1526432a251a241432151a084504250a1502150213064205120321082a5a04360724321402185a051a0425021502130321063a4708380738753a0434321402185a051a0215021306420321080738753a043703240a1a271432151a04250a150215021303210a04340a1432151a0425021303210a04340a1432142502150a1835183a05240a1a2714031815085a3a183a073a753
private theorem box11439_5_gram21_checked : box11439_5_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram21_run (by decide +kernel)

def box11439_5_gram17 : Tree 12 := .split 15 0x81505120a0527032a27143502130321021303210a1834031815021505130 3 10 (-182626880537307) box11439_5_gram18 box11439_5_gram21
private theorem box11439_5_gram17_checked : box11439_5_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram17_run box11439_5_gram17_left_eq box11439_5_gram17_right_eq box11439_5_gram18_checked box11439_5_gram21_checked

private def box11439_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18340538150215085305130))).map Grid.toRows)
private def box11439_5_gram22_run0 : Option (Grid 12) := box11439_5_gram22_run0Rows.map Grid.ofRows
private theorem box11439_5_gram22_run0_eq : (box11439_5_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18340538150215085305130)) = box11439_5_gram22_run0 := by decide +kernel

private theorem box11439_5_gram22_run : box11439_5_gram16_right.bind (run row11439Orientation.signs 8 0xa052a271a18340538150215085305130) = box11439_5_gram22_run0 :=
  box11439_5_gram22_run0_eq

private def box11439_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram22_run0 0 0 3 10 (-182626880537307) false).map Grid.toRows)
private def box11439_5_gram22_left : Option (Grid 12) := box11439_5_gram22_leftRows.map Grid.ofRows
private theorem box11439_5_gram22_left_eq : splitChild? row11439Orientation.signs box11439_5_gram22_run0 0 0 3 10 (-182626880537307) false = box11439_5_gram22_left := by decide +kernel

private def box11439_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram22_run0 0 0 3 10 (-182626880537307) true).map Grid.toRows)
private def box11439_5_gram22_right : Option (Grid 12) := box11439_5_gram22_rightRows.map Grid.ofRows
private theorem box11439_5_gram22_right_eq : splitChild? row11439Orientation.signs box11439_5_gram22_run0 0 0 3 10 (-182626880537307) true = box11439_5_gram22_right := by decide +kernel

private def box11439_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram22_left.bind (run row11439Orientation.signs 4 0xa385853053a885a3))).map Grid.toRows)
private def box11439_5_gram23_run0 : Option (Grid 12) := box11439_5_gram23_run0Rows.map Grid.ofRows
private theorem box11439_5_gram23_run0_eq : (box11439_5_gram22_left.bind (run row11439Orientation.signs 4 0xa385853053a885a3)) = box11439_5_gram23_run0 := by decide +kernel

private theorem box11439_5_gram23_run : box11439_5_gram22_left.bind (run row11439Orientation.signs 4 0xa385853053a885a3) = box11439_5_gram23_run0 :=
  box11439_5_gram23_run0_eq

def box11439_5_gram23 : Tree 12 := .close 4 0xa385853053a885a3
private theorem box11439_5_gram23_checked : box11439_5_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram23_run (by decide +kernel)

private def box11439_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram22_right.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a24182504250824082302130321021a4a183a043607240a1435042508150215082a5a183518370838053a05240a1a27140314350815087a385a3a183a073a7534031))).map Grid.toRows)
private def box11439_5_gram24_run0 : Option (Grid 12) := box11439_5_gram24_run0Rows.map Grid.ofRows
private theorem box11439_5_gram24_run0_eq : (box11439_5_gram22_right.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a24182504250824082302130321021a4a183a043607240a1435042508150215082a5a183518370838053a05240a1a27140314350815087a385a3a183a073a7534031)) = box11439_5_gram24_run0 := by decide +kernel

private def box11439_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram24_run0.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a241))).map Grid.toRows)
private def box11439_5_gram24_run32 : Option (Grid 12) := box11439_5_gram24_run32Rows.map Grid.ofRows
private theorem box11439_5_gram24_run32_eq : (box11439_5_gram24_run0.bind (run row11439Orientation.signs 32 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a241)) = box11439_5_gram24_run32 := by decide +kernel

private def box11439_5_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram24_run32.bind (run row11439Orientation.signs 29 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240))).map Grid.toRows)
private def box11439_5_gram24_run64 : Option (Grid 12) := box11439_5_gram24_run64Rows.map Grid.ofRows
private theorem box11439_5_gram24_run64_eq : (box11439_5_gram24_run32.bind (run row11439Orientation.signs 29 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240)) = box11439_5_gram24_run64 := by decide +kernel

private theorem box11439_5_gram24_run : box11439_5_gram22_right.bind (run row11439Orientation.signs 93 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a24182504250824082302130321021a4a183a043607240a1435042508150215082a5a183518370838053a05240a1a27140314350815087a385a3a183a073a7534031) = box11439_5_gram24_run64 :=
  run_from_eq row11439Orientation.signs 32 61 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a24182504250824082302130321021a4a183a043607240a1435042508150215082a5a183518370838053a05240a1a27140314350815087a385a3a183a073a7534031 box11439_5_gram24_run0_eq (run_from_eq row11439Orientation.signs 32 29 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a241 box11439_5_gram24_run32_eq (box11439_5_gram24_run64_eq))

def box11439_5_gram24 : Tree 12 := .close 93 0x852082a68652805265a08250852060a882a6a04380526052432165a086502130652060a882a586a4a043805264326032432185a065a084a03240213060a882a586a463a485a3a0436432432184a0425032402140213064205310321063a421a440a1a241432151a0425021306420321021a4a083805240a1a24182504250824082302130321021a4a183a043607240a1435042508150215082a5a183518370838053a05240a1a27140314350815087a385a3a183a073a7534031
private theorem box11439_5_gram24_checked : box11439_5_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram24_run (by decide +kernel)

def box11439_5_gram22 : Tree 12 := .split 8 0xa052a271a18340538150215085305130 3 10 (-182626880537307) box11439_5_gram23 box11439_5_gram24
private theorem box11439_5_gram22_checked : box11439_5_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram22_run box11439_5_gram22_left_eq box11439_5_gram22_right_eq box11439_5_gram23_checked box11439_5_gram24_checked

def box11439_5_gram16 : Tree 12 := .split 2 0x85a34253 0 5 (89116408366095) box11439_5_gram17 box11439_5_gram22
private theorem box11439_5_gram16_checked : box11439_5_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram16_run box11439_5_gram16_left_eq box11439_5_gram16_right_eq box11439_5_gram17_checked box11439_5_gram22_checked

private def box11439_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram15_right.bind (run row11439Orientation.signs 15 0x82718170823032107032213051203210a7532130321053a8857321505130))).map Grid.toRows)
private def box11439_5_gram25_run0 : Option (Grid 12) := box11439_5_gram25_run0Rows.map Grid.ofRows
private theorem box11439_5_gram25_run0_eq : (box11439_5_gram15_right.bind (run row11439Orientation.signs 15 0x82718170823032107032213051203210a7532130321053a8857321505130)) = box11439_5_gram25_run0 := by decide +kernel

private theorem box11439_5_gram25_run : box11439_5_gram15_right.bind (run row11439Orientation.signs 15 0x82718170823032107032213051203210a7532130321053a8857321505130) = box11439_5_gram25_run0 :=
  box11439_5_gram25_run0_eq

private def box11439_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram25_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11439_5_gram25_left : Option (Grid 12) := box11439_5_gram25_leftRows.map Grid.ofRows
private theorem box11439_5_gram25_left_eq : splitChild? row11439Orientation.signs box11439_5_gram25_run0 0 0 0 5 (89116408366095) false = box11439_5_gram25_left := by decide +kernel

private def box11439_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram25_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11439_5_gram25_right : Option (Grid 12) := box11439_5_gram25_rightRows.map Grid.ofRows
private theorem box11439_5_gram25_right_eq : splitChild? row11439Orientation.signs box11439_5_gram25_run0 0 0 0 5 (89116408366095) true = box11439_5_gram25_right := by decide +kernel

private def box11439_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram25_left.bind (run row11439Orientation.signs 6 0x532032102130321021505130))).map Grid.toRows)
private def box11439_5_gram26_run0 : Option (Grid 12) := box11439_5_gram26_run0Rows.map Grid.ofRows
private theorem box11439_5_gram26_run0_eq : (box11439_5_gram25_left.bind (run row11439Orientation.signs 6 0x532032102130321021505130)) = box11439_5_gram26_run0 := by decide +kernel

private theorem box11439_5_gram26_run : box11439_5_gram25_left.bind (run row11439Orientation.signs 6 0x532032102130321021505130) = box11439_5_gram26_run0 :=
  box11439_5_gram26_run0_eq

def box11439_5_gram26 : Tree 12 := .close 6 0x532032102130321021505130
private theorem box11439_5_gram26_checked : box11439_5_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram26_run (by decide +kernel)

private def box11439_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram25_right.bind (run row11439Orientation.signs 32 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143a043617292414031432184a02130321042539143a043a0524031432121303210a27676a542534321213032104253432143504250213061203210405121505130))).map Grid.toRows)
private def box11439_5_gram27_run0 : Option (Grid 12) := box11439_5_gram27_run0Rows.map Grid.ofRows
private theorem box11439_5_gram27_run0_eq : (box11439_5_gram25_right.bind (run row11439Orientation.signs 32 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143a043617292414031432184a02130321042539143a043a0524031432121303210a27676a542534321213032104253432143504250213061203210405121505130)) = box11439_5_gram27_run0 := by decide +kernel

private def box11439_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram27_run0.bind (run row11439Orientation.signs 32 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143))).map Grid.toRows)
private def box11439_5_gram27_run32 : Option (Grid 12) := box11439_5_gram27_run32Rows.map Grid.ofRows
private theorem box11439_5_gram27_run32_eq : (box11439_5_gram27_run0.bind (run row11439Orientation.signs 32 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143)) = box11439_5_gram27_run32 := by decide +kernel

private theorem box11439_5_gram27_run : box11439_5_gram25_right.bind (run row11439Orientation.signs 64 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143a043617292414031432184a02130321042539143a043a0524031432121303210a27676a542534321213032104253432143504250213061203210405121505130) = box11439_5_gram27_run32 :=
  run_from_eq row11439Orientation.signs 32 32 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143a043617292414031432184a02130321042539143a043a0524031432121303210a27676a542534321213032104253432143504250213061203210405121505130 box11439_5_gram27_run0_eq (box11439_5_gram27_run32_eq)

private def box11439_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram27_run32 0 0 3 10 (-182626880537307) false).map Grid.toRows)
private def box11439_5_gram27_left : Option (Grid 12) := box11439_5_gram27_leftRows.map Grid.ofRows
private theorem box11439_5_gram27_left_eq : splitChild? row11439Orientation.signs box11439_5_gram27_run32 0 0 3 10 (-182626880537307) false = box11439_5_gram27_left := by decide +kernel

private def box11439_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram27_run32 0 0 3 10 (-182626880537307) true).map Grid.toRows)
private def box11439_5_gram27_right : Option (Grid 12) := box11439_5_gram27_rightRows.map Grid.ofRows
private theorem box11439_5_gram27_right_eq : splitChild? row11439Orientation.signs box11439_5_gram27_run32 0 0 3 10 (-182626880537307) true = box11439_5_gram27_right := by decide +kernel

private def box11439_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram27_left.bind (run row11439Orientation.signs 3 0xa076a75353a8))).map Grid.toRows)
private def box11439_5_gram28_run0 : Option (Grid 12) := box11439_5_gram28_run0Rows.map Grid.ofRows
private theorem box11439_5_gram28_run0_eq : (box11439_5_gram27_left.bind (run row11439Orientation.signs 3 0xa076a75353a8)) = box11439_5_gram28_run0 := by decide +kernel

private theorem box11439_5_gram28_run : box11439_5_gram27_left.bind (run row11439Orientation.signs 3 0xa076a75353a8) = box11439_5_gram28_run0 :=
  box11439_5_gram28_run0_eq

def box11439_5_gram28 : Tree 12 := .close 3 0xa076a75353a8
private theorem box11439_5_gram28_checked : box11439_5_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram28_run (by decide +kernel)

private def box11439_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram27_right.bind (run row11439Orientation.signs 32 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052653265a0852063a853a860a882a6b27663a48653a0436432603276a140a163a585a3a1836452653263a165718250815093a853a885a3a183a243a043617276a1))).map Grid.toRows)
private def box11439_5_gram29_run0 : Option (Grid 12) := box11439_5_gram29_run0Rows.map Grid.ofRows
private theorem box11439_5_gram29_run0_eq : (box11439_5_gram27_right.bind (run row11439Orientation.signs 32 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052653265a0852063a853a860a882a6b27663a48653a0436432603276a140a163a585a3a1836452653263a165718250815093a853a885a3a183a243a043617276a1)) = box11439_5_gram29_run0 := by decide +kernel

private def box11439_5_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram29_run0.bind (run row11439Orientation.signs 22 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052))).map Grid.toRows)
private def box11439_5_gram29_run32 : Option (Grid 12) := box11439_5_gram29_run32Rows.map Grid.ofRows
private theorem box11439_5_gram29_run32_eq : (box11439_5_gram29_run0.bind (run row11439Orientation.signs 22 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052)) = box11439_5_gram29_run32 := by decide +kernel

private theorem box11439_5_gram29_run : box11439_5_gram27_right.bind (run row11439Orientation.signs 54 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052653265a0852063a853a860a882a6b27663a48653a0436432603276a140a163a585a3a1836452653263a165718250815093a853a885a3a183a243a043617276a1) = box11439_5_gram29_run32 :=
  run_from_eq row11439Orientation.signs 32 22 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052653265a0852063a853a860a882a6b27663a48653a0436432603276a140a163a585a3a1836452653263a165718250815093a853a885a3a183a243a043617276a1 box11439_5_gram29_run0_eq (box11439_5_gram29_run32_eq)

def box11439_5_gram29 : Tree 12 := .close 54 0x9653954393825362635265328231432165a021306320321060a892b682a62183a08386534253924380526052653265a0852063a853a860a882a6b27663a48653a0436432603276a140a163a585a3a1836452653263a165718250815093a853a885a3a183a243a043617276a1
private theorem box11439_5_gram29_checked : box11439_5_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram29_run (by decide +kernel)

def box11439_5_gram27 : Tree 12 := .split 64 0xa1838143617276a1432184a0a18342538143a043617276a14031432184a0a043617276a1a18342538143617276a14031432184a0213051203210a18342538143a043617292414031432184a02130321042539143a043a0524031432121303210a27676a542534321213032104253432143504250213061203210405121505130 3 10 (-182626880537307) box11439_5_gram28 box11439_5_gram29
private theorem box11439_5_gram27_checked : box11439_5_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram25_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram27_run box11439_5_gram27_left_eq box11439_5_gram27_right_eq box11439_5_gram28_checked box11439_5_gram29_checked

def box11439_5_gram25 : Tree 12 := .split 15 0x82718170823032107032213051203210a7532130321053a8857321505130 0 5 (89116408366095) box11439_5_gram26 box11439_5_gram27
private theorem box11439_5_gram25_checked : box11439_5_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram25_run box11439_5_gram25_left_eq box11439_5_gram25_right_eq box11439_5_gram26_checked box11439_5_gram27_checked

def box11439_5_gram15 : Tree 12 := .split 5 0x6072708393a887a3a753 3 5 (-61260152432203) box11439_5_gram16 box11439_5_gram25
private theorem box11439_5_gram15_checked : box11439_5_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram15_run box11439_5_gram15_left_eq box11439_5_gram15_right_eq box11439_5_gram16_checked box11439_5_gram25_checked

private theorem box11439_5_gram30_run : box11439_5_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_5_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_5_gram14_right

private def box11439_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram14_right 0 0 3 5 (-61260152432203) false).map Grid.toRows)
private def box11439_5_gram30_left : Option (Grid 12) := box11439_5_gram30_leftRows.map Grid.ofRows
private theorem box11439_5_gram30_left_eq : splitChild? row11439Orientation.signs box11439_5_gram14_right 0 0 3 5 (-61260152432203) false = box11439_5_gram30_left := by decide +kernel

private def box11439_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram14_right 0 0 3 5 (-61260152432203) true).map Grid.toRows)
private def box11439_5_gram30_right : Option (Grid 12) := box11439_5_gram30_rightRows.map Grid.ofRows
private theorem box11439_5_gram30_right_eq : splitChild? row11439Orientation.signs box11439_5_gram14_right 0 0 3 5 (-61260152432203) true = box11439_5_gram30_right := by decide +kernel

private def box11439_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram30_left.bind (run row11439Orientation.signs 22 0x4031435040314350403143504031435040314350403143502130a073403132707083875385a3a75342537053))).map Grid.toRows)
private def box11439_5_gram31_run0 : Option (Grid 12) := box11439_5_gram31_run0Rows.map Grid.ofRows
private theorem box11439_5_gram31_run0_eq : (box11439_5_gram30_left.bind (run row11439Orientation.signs 22 0x4031435040314350403143504031435040314350403143502130a073403132707083875385a3a75342537053)) = box11439_5_gram31_run0 := by decide +kernel

private theorem box11439_5_gram31_run : box11439_5_gram30_left.bind (run row11439Orientation.signs 22 0x4031435040314350403143504031435040314350403143502130a073403132707083875385a3a75342537053) = box11439_5_gram31_run0 :=
  box11439_5_gram31_run0_eq

private def box11439_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram31_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11439_5_gram31_left : Option (Grid 12) := box11439_5_gram31_leftRows.map Grid.ofRows
private theorem box11439_5_gram31_left_eq : splitChild? row11439Orientation.signs box11439_5_gram31_run0 0 0 0 5 (89116408366095) false = box11439_5_gram31_left := by decide +kernel

private def box11439_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram31_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11439_5_gram31_right : Option (Grid 12) := box11439_5_gram31_rightRows.map Grid.ofRows
private theorem box11439_5_gram31_right_eq : splitChild? row11439Orientation.signs box11439_5_gram31_run0 0 0 0 5 (89116408366095) true = box11439_5_gram31_right := by decide +kernel

private def box11439_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram31_left.bind (run row11439Orientation.signs 32 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152a0527032a2714031432142508150213051203210a183873240314321435082504250815021305120321082714031435082302130321040314350815021505130))).map Grid.toRows)
private def box11439_5_gram32_run0 : Option (Grid 12) := box11439_5_gram32_run0Rows.map Grid.ofRows
private theorem box11439_5_gram32_run0_eq : (box11439_5_gram31_left.bind (run row11439Orientation.signs 32 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152a0527032a2714031432142508150213051203210a183873240314321435082504250815021305120321082714031435082302130321040314350815021505130)) = box11439_5_gram32_run0 := by decide +kernel

private def box11439_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram32_run0.bind (run row11439Orientation.signs 32 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152))).map Grid.toRows)
private def box11439_5_gram32_run32 : Option (Grid 12) := box11439_5_gram32_run32Rows.map Grid.ofRows
private theorem box11439_5_gram32_run32_eq : (box11439_5_gram32_run0.bind (run row11439Orientation.signs 32 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152)) = box11439_5_gram32_run32 := by decide +kernel

private def box11439_5_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram32_run32.bind (run row11439Orientation.signs 32 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a18351838073))).map Grid.toRows)
private def box11439_5_gram32_run64 : Option (Grid 12) := box11439_5_gram32_run64Rows.map Grid.ofRows
private theorem box11439_5_gram32_run64_eq : (box11439_5_gram32_run32.bind (run row11439Orientation.signs 32 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a18351838073)) = box11439_5_gram32_run64 := by decide +kernel

private def box11439_5_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram32_run64.bind (run row11439Orientation.signs 17 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150))).map Grid.toRows)
private def box11439_5_gram32_run96 : Option (Grid 12) := box11439_5_gram32_run96Rows.map Grid.ofRows
private theorem box11439_5_gram32_run96_eq : (box11439_5_gram32_run64.bind (run row11439Orientation.signs 17 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150)) = box11439_5_gram32_run96 := by decide +kernel

private theorem box11439_5_gram32_run : box11439_5_gram31_left.bind (run row11439Orientation.signs 113 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152a0527032a2714031432142508150213051203210a183873240314321435082504250815021305120321082714031435082302130321040314350815021505130) = box11439_5_gram32_run96 :=
  run_from_eq row11439Orientation.signs 32 81 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152a0527032a2714031432142508150213051203210a183873240314321435082504250815021305120321082714031435082302130321040314350815021505130 box11439_5_gram32_run0_eq (run_from_eq row11439Orientation.signs 32 49 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152 box11439_5_gram32_run32_eq (run_from_eq row11439Orientation.signs 32 17 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a18351838073 box11439_5_gram32_run64_eq (box11439_5_gram32_run96_eq)))

def box11439_5_gram32 : Tree 12 := .close 113 0x52a1a24151a0a450a150a130a04342a140a1a251432151a0a450a2504250a1502150a13021305120a3103210a04340a1432151a04250a1502150213051203210a1835183a043a15240a1a271432185a0a78042508150215021303210a183518380738753a043a152a05240a1a271432185a04250815021505120a1835183a043a152a052a2714031432185a0a780425081502150213051203210a1835183a043a152a0527032a2714031432142508150213051203210a183873240314321435082504250815021305120321082714031435082302130321040314350815021505130
private theorem box11439_5_gram32_checked : box11439_5_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram32_run (by decide +kernel)

private def box11439_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram31_right.bind (run row11439Orientation.signs 18 0xa073a052a271a7808230a052a271a24142502150a1837053405340314350815085305130))).map Grid.toRows)
private def box11439_5_gram33_run0 : Option (Grid 12) := box11439_5_gram33_run0Rows.map Grid.ofRows
private theorem box11439_5_gram33_run0_eq : (box11439_5_gram31_right.bind (run row11439Orientation.signs 18 0xa073a052a271a7808230a052a271a24142502150a1837053405340314350815085305130)) = box11439_5_gram33_run0 := by decide +kernel

private theorem box11439_5_gram33_run : box11439_5_gram31_right.bind (run row11439Orientation.signs 18 0xa073a052a271a7808230a052a271a24142502150a1837053405340314350815085305130) = box11439_5_gram33_run0 :=
  box11439_5_gram33_run0_eq

private def box11439_5_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram33_run0 0 0 3 10 (-135871644451701) false).map Grid.toRows)
private def box11439_5_gram33_left : Option (Grid 12) := box11439_5_gram33_leftRows.map Grid.ofRows
private theorem box11439_5_gram33_left_eq : splitChild? row11439Orientation.signs box11439_5_gram33_run0 0 0 3 10 (-135871644451701) false = box11439_5_gram33_left := by decide +kernel

private def box11439_5_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram33_run0 0 0 3 10 (-135871644451701) true).map Grid.toRows)
private def box11439_5_gram33_right : Option (Grid 12) := box11439_5_gram33_rightRows.map Grid.ofRows
private theorem box11439_5_gram33_right_eq : splitChild? row11439Orientation.signs box11439_5_gram33_run0 0 0 3 10 (-135871644451701) true = box11439_5_gram33_right := by decide +kernel

private def box11439_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram33_left.bind (run row11439Orientation.signs 31 0xa4304320a47540a342534053a0437432432143a042502130a710321021a4a04340a1a241435042502150a1835183a05240a1a271815085a3a183a073a753))).map Grid.toRows)
private def box11439_5_gram34_run0 : Option (Grid 12) := box11439_5_gram34_run0Rows.map Grid.ofRows
private theorem box11439_5_gram34_run0_eq : (box11439_5_gram33_left.bind (run row11439Orientation.signs 31 0xa4304320a47540a342534053a0437432432143a042502130a710321021a4a04340a1a241435042502150a1835183a05240a1a271815085a3a183a073a753)) = box11439_5_gram34_run0 := by decide +kernel

private theorem box11439_5_gram34_run : box11439_5_gram33_left.bind (run row11439Orientation.signs 31 0xa4304320a47540a342534053a0437432432143a042502130a710321021a4a04340a1a241435042502150a1835183a05240a1a271815085a3a183a073a753) = box11439_5_gram34_run0 :=
  box11439_5_gram34_run0_eq

def box11439_5_gram34 : Tree 12 := .close 31 0xa4304320a47540a342534053a0437432432143a042502130a710321021a4a04340a1a241435042502150a1835183a05240a1a271815085a3a183a073a753
private theorem box11439_5_gram34_checked : box11439_5_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram34_run (by decide +kernel)

private def box11439_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram33_right.bind (run row11439Orientation.signs 16 0x872187a081a071a0a170213082a532a585a370a3a183a073a753a052a271a130))).map Grid.toRows)
private def box11439_5_gram35_run0 : Option (Grid 12) := box11439_5_gram35_run0Rows.map Grid.ofRows
private theorem box11439_5_gram35_run0_eq : (box11439_5_gram33_right.bind (run row11439Orientation.signs 16 0x872187a081a071a0a170213082a532a585a370a3a183a073a753a052a271a130)) = box11439_5_gram35_run0 := by decide +kernel

private theorem box11439_5_gram35_run : box11439_5_gram33_right.bind (run row11439Orientation.signs 16 0x872187a081a071a0a170213082a532a585a370a3a183a073a753a052a271a130) = box11439_5_gram35_run0 :=
  box11439_5_gram35_run0_eq

def box11439_5_gram35 : Tree 12 := .close 16 0x872187a081a071a0a170213082a532a585a370a3a183a073a753a052a271a130
private theorem box11439_5_gram35_checked : box11439_5_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram33_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram35_run (by decide +kernel)

def box11439_5_gram33 : Tree 12 := .split 18 0xa073a052a271a7808230a052a271a24142502150a1837053405340314350815085305130 3 10 (-135871644451701) box11439_5_gram34 box11439_5_gram35
private theorem box11439_5_gram33_checked : box11439_5_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram33_run box11439_5_gram33_left_eq box11439_5_gram33_right_eq box11439_5_gram34_checked box11439_5_gram35_checked

def box11439_5_gram31 : Tree 12 := .split 22 0x4031435040314350403143504031435040314350403143502130a073403132707083875385a3a75342537053 0 5 (89116408366095) box11439_5_gram32 box11439_5_gram33
private theorem box11439_5_gram31_checked : box11439_5_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_5_gram31_run box11439_5_gram31_left_eq box11439_5_gram31_right_eq box11439_5_gram32_checked box11439_5_gram33_checked

private def box11439_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram30_right.bind (run row11439Orientation.signs 10 0x213051203210213032102130321085a321505130))).map Grid.toRows)
private def box11439_5_gram36_run0 : Option (Grid 12) := box11439_5_gram36_run0Rows.map Grid.ofRows
private theorem box11439_5_gram36_run0_eq : (box11439_5_gram30_right.bind (run row11439Orientation.signs 10 0x213051203210213032102130321085a321505130)) = box11439_5_gram36_run0 := by decide +kernel

private theorem box11439_5_gram36_run : box11439_5_gram30_right.bind (run row11439Orientation.signs 10 0x213051203210213032102130321085a321505130) = box11439_5_gram36_run0 :=
  box11439_5_gram36_run0_eq

private def box11439_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram36_run0 0 0 0 5 (89116408366095) false).map Grid.toRows)
private def box11439_5_gram36_left : Option (Grid 12) := box11439_5_gram36_leftRows.map Grid.ofRows
private theorem box11439_5_gram36_left_eq : splitChild? row11439Orientation.signs box11439_5_gram36_run0 0 0 0 5 (89116408366095) false = box11439_5_gram36_left := by decide +kernel

private def box11439_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_5_gram36_run0 0 0 0 5 (89116408366095) true).map Grid.toRows)
private def box11439_5_gram36_right : Option (Grid 12) := box11439_5_gram36_rightRows.map Grid.ofRows
private theorem box11439_5_gram36_right_eq : splitChild? row11439Orientation.signs box11439_5_gram36_run0 0 0 0 5 (89116408366095) true = box11439_5_gram36_right := by decide +kernel

private def box11439_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram36_left.bind (run row11439Orientation.signs 20 0x10a3a183a043a352a152a0525132a24150212130532043203210a183425140518150215051305120))).map Grid.toRows)
private def box11439_5_gram37_run0 : Option (Grid 12) := box11439_5_gram37_run0Rows.map Grid.ofRows
private theorem box11439_5_gram37_run0_eq : (box11439_5_gram36_left.bind (run row11439Orientation.signs 20 0x10a3a183a043a352a152a0525132a24150212130532043203210a183425140518150215051305120)) = box11439_5_gram37_run0 := by decide +kernel

private theorem box11439_5_gram37_run : box11439_5_gram36_left.bind (run row11439Orientation.signs 20 0x10a3a183a043a352a152a0525132a24150212130532043203210a183425140518150215051305120) = box11439_5_gram37_run0 :=
  box11439_5_gram37_run0_eq

def box11439_5_gram37 : Tree 12 := .close 20 0x10a3a183a043a352a152a0525132a24150212130532043203210a183425140518150215051305120
private theorem box11439_5_gram37_checked : box11439_5_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_5_gram37_run (by decide +kernel)

private def box11439_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram36_right.bind (run row11439Orientation.signs 32 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a0436072645242a170a140a1432151a0a150a130a1834253a04365a2a152a052403143218150213051203210a2534253a24343214250213043103210405121505130))).map Grid.toRows)
private def box11439_5_gram38_run0 : Option (Grid 12) := box11439_5_gram38_run0Rows.map Grid.ofRows
private theorem box11439_5_gram38_run0_eq : (box11439_5_gram36_right.bind (run row11439Orientation.signs 32 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a0436072645242a170a140a1432151a0a150a130a1834253a04365a2a152a052403143218150213051203210a2534253a24343214250213043103210405121505130)) = box11439_5_gram38_run0 := by decide +kernel

private def box11439_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_5_gram38_run0.bind (run row11439Orientation.signs 30 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a043))).map Grid.toRows)
private def box11439_5_gram38_run32 : Option (Grid 12) := box11439_5_gram38_run32Rows.map Grid.ofRows
private theorem box11439_5_gram38_run32_eq : (box11439_5_gram38_run0.bind (run row11439Orientation.signs 30 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a043)) = box11439_5_gram38_run32 := by decide +kernel

private theorem box11439_5_gram38_run : box11439_5_gram36_right.bind (run row11439Orientation.signs 62 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a0436072645242a170a140a1432151a0a150a130a1834253a04365a2a152a052403143218150213051203210a2534253a24343214250213043103210405121505130) = box11439_5_gram38_run32 :=
  run_from_eq row11439Orientation.signs 32 30 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a0436072645242a170a140a1432151a0a150a130a1834253a04365a2a152a052403143218150213051203210a2534253a24343214250213043103210405121505130 box11439_5_gram38_run0_eq (box11439_5_gram38_run32_eq)

def box11439_5_gram38 : Tree 12 := .close 62 0xa26161a0a1302130321060a886a421a4a04361a26152a1426532643263a142a140a1a241a421432184a043a02150a340a13021306120321021a4a0436072645242a170a140a1432151a0a150a130a1834253a04365a2a152a052403143218150213051203210a2534253a24343214250213043103210405121505130
private theorem box11439_5_gram38_checked : box11439_5_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_5_gram38_run (by decide +kernel)

def box11439_5_gram36 : Tree 12 := .split 10 0x213051203210213032102130321085a321505130 0 5 (89116408366095) box11439_5_gram37 box11439_5_gram38
private theorem box11439_5_gram36_checked : box11439_5_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram36_run box11439_5_gram36_left_eq box11439_5_gram36_right_eq box11439_5_gram37_checked box11439_5_gram38_checked

def box11439_5_gram30 : Tree 12 := .split 0 0x0 3 5 (-61260152432203) box11439_5_gram31 box11439_5_gram36
private theorem box11439_5_gram30_checked : box11439_5_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram30_run box11439_5_gram30_left_eq box11439_5_gram30_right_eq box11439_5_gram31_checked box11439_5_gram36_checked

def box11439_5_gram14 : Tree 12 := .split 0 0x0 3 10 (-159249262494504) box11439_5_gram15 box11439_5_gram30
theorem box11439_5_gram14_checked : box11439_5_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_5_gram14_run box11439_5_gram14_left_eq box11439_5_gram14_right_eq box11439_5_gram15_checked box11439_5_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
