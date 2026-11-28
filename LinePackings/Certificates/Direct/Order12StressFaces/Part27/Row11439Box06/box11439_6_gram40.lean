module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box06.Bounds

/-! # Gram checks for row 11439 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_6_gram40_run : box11439_6_gram18_right.bind (run row11439Orientation.signs 0 0x0) = box11439_6_gram18_right :=
  run_from_zero row11439Orientation.signs 0 box11439_6_gram18_right

private def box11439_6_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram18_right 0 0 3 10 (-159796477886777) false).map Grid.toRows)
private def box11439_6_gram40_left : Option (Grid 12) := box11439_6_gram40_leftRows.map Grid.ofRows
private theorem box11439_6_gram40_left_eq : splitChild? row11439Orientation.signs box11439_6_gram18_right 0 0 3 10 (-159796477886777) false = box11439_6_gram40_left := by decide +kernel

private def box11439_6_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram18_right 0 0 3 10 (-159796477886777) true).map Grid.toRows)
private def box11439_6_gram40_right : Option (Grid 12) := box11439_6_gram40_rightRows.map Grid.ofRows
private theorem box11439_6_gram40_right_eq : splitChild? row11439Orientation.signs box11439_6_gram18_right 0 0 3 10 (-159796477886777) true = box11439_6_gram40_right := by decide +kernel

private def box11439_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram40_left.bind (run row11439Orientation.signs 1 0x8753))).map Grid.toRows)
private def box11439_6_gram41_run0 : Option (Grid 12) := box11439_6_gram41_run0Rows.map Grid.ofRows
private theorem box11439_6_gram41_run0_eq : (box11439_6_gram40_left.bind (run row11439Orientation.signs 1 0x8753)) = box11439_6_gram41_run0 := by decide +kernel

private theorem box11439_6_gram41_run : box11439_6_gram40_left.bind (run row11439Orientation.signs 1 0x8753) = box11439_6_gram41_run0 :=
  box11439_6_gram41_run0_eq

private def box11439_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram41_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram41_left : Option (Grid 12) := box11439_6_gram41_leftRows.map Grid.ofRows
private theorem box11439_6_gram41_left_eq : splitChild? row11439Orientation.signs box11439_6_gram41_run0 0 0 0 5 (66565018421401) false = box11439_6_gram41_left := by decide +kernel

private def box11439_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram41_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram41_right : Option (Grid 12) := box11439_6_gram41_rightRows.map Grid.ofRows
private theorem box11439_6_gram41_right_eq : splitChild? row11439Orientation.signs box11439_6_gram41_run0 0 0 0 5 (66565018421401) true = box11439_6_gram41_right := by decide +kernel

private def box11439_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram41_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_6_gram42_run0 : Option (Grid 12) := box11439_6_gram42_run0Rows.map Grid.ofRows
private theorem box11439_6_gram42_run0_eq : (box11439_6_gram41_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_6_gram42_run0 := by decide +kernel

private theorem box11439_6_gram42_run : box11439_6_gram41_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_6_gram42_run0 :=
  box11439_6_gram42_run0_eq

def box11439_6_gram42 : Tree 12 := .close 3 0x312021505130
private theorem box11439_6_gram42_checked : box11439_6_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram41_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram42_run (by decide +kernel)

private def box11439_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram41_right.bind (run row11439Orientation.signs 7 0x2130321082302130321021505130))).map Grid.toRows)
private def box11439_6_gram43_run0 : Option (Grid 12) := box11439_6_gram43_run0Rows.map Grid.ofRows
private theorem box11439_6_gram43_run0_eq : (box11439_6_gram41_right.bind (run row11439Orientation.signs 7 0x2130321082302130321021505130)) = box11439_6_gram43_run0 := by decide +kernel

private theorem box11439_6_gram43_run : box11439_6_gram41_right.bind (run row11439Orientation.signs 7 0x2130321082302130321021505130) = box11439_6_gram43_run0 :=
  box11439_6_gram43_run0_eq

private def box11439_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram43_run0 0 0 3 10 (-183085206186910) false).map Grid.toRows)
private def box11439_6_gram43_left : Option (Grid 12) := box11439_6_gram43_leftRows.map Grid.ofRows
private theorem box11439_6_gram43_left_eq : splitChild? row11439Orientation.signs box11439_6_gram43_run0 0 0 3 10 (-183085206186910) false = box11439_6_gram43_left := by decide +kernel

private def box11439_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram43_run0 0 0 3 10 (-183085206186910) true).map Grid.toRows)
private def box11439_6_gram43_right : Option (Grid 12) := box11439_6_gram43_rightRows.map Grid.ofRows
private theorem box11439_6_gram43_right_eq : splitChild? row11439Orientation.signs box11439_6_gram43_run0 0 0 3 10 (-183085206186910) true = box11439_6_gram43_right := by decide +kernel

private def box11439_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram43_left.bind (run row11439Orientation.signs 15 0xa076a75353a8a38585a353a8a38585a353a8a38585a353a885a787a3a753))).map Grid.toRows)
private def box11439_6_gram44_run0 : Option (Grid 12) := box11439_6_gram44_run0Rows.map Grid.ofRows
private theorem box11439_6_gram44_run0_eq : (box11439_6_gram43_left.bind (run row11439Orientation.signs 15 0xa076a75353a8a38585a353a8a38585a353a8a38585a353a885a787a3a753)) = box11439_6_gram44_run0 := by decide +kernel

private theorem box11439_6_gram44_run : box11439_6_gram43_left.bind (run row11439Orientation.signs 15 0xa076a75353a8a38585a353a8a38585a353a8a38585a353a885a787a3a753) = box11439_6_gram44_run0 :=
  box11439_6_gram44_run0_eq

def box11439_6_gram44 : Tree 12 := .close 15 0xa076a75353a8a38585a353a8a38585a353a8a38585a353a885a787a3a753
private theorem box11439_6_gram44_checked : box11439_6_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram44_run (by decide +kernel)

private def box11439_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram43_right.bind (run row11439Orientation.signs 32 0x215021303210a183518381722130321021505183a753875342538172827182302130321082a585a361a3a18381726072215053a882a585a351837083817293a853a882a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram45_run0 : Option (Grid 12) := box11439_6_gram45_run0Rows.map Grid.ofRows
private theorem box11439_6_gram45_run0_eq : (box11439_6_gram43_right.bind (run row11439Orientation.signs 32 0x215021303210a183518381722130321021505183a753875342538172827182302130321082a585a361a3a18381726072215053a882a585a351837083817293a853a882a587a385a3a753)) = box11439_6_gram45_run0 := by decide +kernel

private def box11439_6_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram45_run0.bind (run row11439Orientation.signs 5 0x215021303210a1835183))).map Grid.toRows)
private def box11439_6_gram45_run32 : Option (Grid 12) := box11439_6_gram45_run32Rows.map Grid.ofRows
private theorem box11439_6_gram45_run32_eq : (box11439_6_gram45_run0.bind (run row11439Orientation.signs 5 0x215021303210a1835183)) = box11439_6_gram45_run32 := by decide +kernel

private theorem box11439_6_gram45_run : box11439_6_gram43_right.bind (run row11439Orientation.signs 37 0x215021303210a183518381722130321021505183a753875342538172827182302130321082a585a361a3a18381726072215053a882a585a351837083817293a853a882a587a385a3a753) = box11439_6_gram45_run32 :=
  run_from_eq row11439Orientation.signs 32 5 0x215021303210a183518381722130321021505183a753875342538172827182302130321082a585a361a3a18381726072215053a882a585a351837083817293a853a882a587a385a3a753 box11439_6_gram45_run0_eq (box11439_6_gram45_run32_eq)

private def box11439_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram45_run32 0 0 0 5 (89815473589112) false).map Grid.toRows)
private def box11439_6_gram45_left : Option (Grid 12) := box11439_6_gram45_leftRows.map Grid.ofRows
private theorem box11439_6_gram45_left_eq : splitChild? row11439Orientation.signs box11439_6_gram45_run32 0 0 0 5 (89815473589112) false = box11439_6_gram45_left := by decide +kernel

private def box11439_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram45_run32 0 0 0 5 (89815473589112) true).map Grid.toRows)
private def box11439_6_gram45_right : Option (Grid 12) := box11439_6_gram45_rightRows.map Grid.ofRows
private theorem box11439_6_gram45_right_eq : splitChild? row11439Orientation.signs box11439_6_gram45_run32 0 0 0 5 (89815473589112) true = box11439_6_gram45_right := by decide +kernel

private def box11439_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram45_left.bind (run row11439Orientation.signs 32 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a75386534253a053705391436372617265327132703276a163a1432185a02130532032109154a07380736172a052703276a1a27142513250215051302130612051203210))).map Grid.toRows)
private def box11439_6_gram46_run0 : Option (Grid 12) := box11439_6_gram46_run0Rows.map Grid.ofRows
private theorem box11439_6_gram46_run0_eq : (box11439_6_gram45_left.bind (run row11439Orientation.signs 32 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a75386534253a053705391436372617265327132703276a163a1432185a02130532032109154a07380736172a052703276a1a27142513250215051302130612051203210)) = box11439_6_gram46_run0 := by decide +kernel

private def box11439_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram46_run0.bind (run row11439Orientation.signs 32 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a7538653))).map Grid.toRows)
private def box11439_6_gram46_run32 : Option (Grid 12) := box11439_6_gram46_run32Rows.map Grid.ofRows
private theorem box11439_6_gram46_run32_eq : (box11439_6_gram46_run0.bind (run row11439Orientation.signs 32 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a7538653)) = box11439_6_gram46_run32 := by decide +kernel

private def box11439_6_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram46_run32.bind (run row11439Orientation.signs 5 0x21646154649342935183))).map Grid.toRows)
private def box11439_6_gram46_run64 : Option (Grid 12) := box11439_6_gram46_run64Rows.map Grid.ofRows
private theorem box11439_6_gram46_run64_eq : (box11439_6_gram46_run32.bind (run row11439Orientation.signs 5 0x21646154649342935183)) = box11439_6_gram46_run64 := by decide +kernel

private theorem box11439_6_gram46_run : box11439_6_gram45_left.bind (run row11439Orientation.signs 69 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a75386534253a053705391436372617265327132703276a163a1432185a02130532032109154a07380736172a052703276a1a27142513250215051302130612051203210) = box11439_6_gram46_run64 :=
  run_from_eq row11439Orientation.signs 32 37 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a75386534253a053705391436372617265327132703276a163a1432185a02130532032109154a07380736172a052703276a1a27142513250215051302130612051203210 box11439_6_gram46_run0_eq (run_from_eq row11439Orientation.signs 32 5 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a7538653 box11439_6_gram46_run32_eq (box11439_6_gram46_run64_eq))

def box11439_6_gram46 : Tree 12 := .close 69 0x21646154649342935183926396534253954365829382867263726172643276a19241853182314321a1508150723071302130642053205120321092b682a6b27663a5638585a3a75386534253a053705391436372617265327132703276a163a1432185a02130532032109154a07380736172a052703276a1a27142513250215051302130612051203210
private theorem box11439_6_gram46_checked : box11439_6_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram46_run (by decide +kernel)

private def box11439_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram45_right.bind (run row11439Orientation.signs 32 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a4807386536432603263a464536452653263a1657143214250213051203210617276a140a121303210a073617276a16172a052703276a1a271325021505130213061203210))).map Grid.toRows)
private def box11439_6_gram47_run0 : Option (Grid 12) := box11439_6_gram47_run0Rows.map Grid.ofRows
private theorem box11439_6_gram47_run0_eq : (box11439_6_gram45_right.bind (run row11439Orientation.signs 32 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a4807386536432603263a464536452653263a1657143214250213051203210617276a140a121303210a073617276a16172a052703276a1a271325021505130213061203210)) = box11439_6_gram47_run0 := by decide +kernel

private def box11439_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram47_run0.bind (run row11439Orientation.signs 32 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a480738653))).map Grid.toRows)
private def box11439_6_gram47_run32 : Option (Grid 12) := box11439_6_gram47_run32Rows.map Grid.ofRows
private theorem box11439_6_gram47_run32_eq : (box11439_6_gram47_run0.bind (run row11439Orientation.signs 32 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a480738653)) = box11439_6_gram47_run32 := by decide +kernel

private def box11439_6_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram47_run32.bind (run row11439Orientation.signs 2 0x80a6a086))).map Grid.toRows)
private def box11439_6_gram47_run64 : Option (Grid 12) := box11439_6_gram47_run64Rows.map Grid.ofRows
private theorem box11439_6_gram47_run64_eq : (box11439_6_gram47_run32.bind (run row11439Orientation.signs 2 0x80a6a086)) = box11439_6_gram47_run64 := by decide +kernel

private theorem box11439_6_gram47_run : box11439_6_gram45_right.bind (run row11439Orientation.signs 66 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a4807386536432603263a464536452653263a1657143214250213051203210617276a140a121303210a073617276a16172a052703276a1a271325021505130213061203210) = box11439_6_gram47_run64 :=
  run_from_eq row11439Orientation.signs 32 34 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a4807386536432603263a464536452653263a1657143214250213051203210617276a140a121303210a073617276a16172a052703276a1a271325021505130213061203210 box11439_6_gram47_run0_eq (run_from_eq row11439Orientation.signs 32 2 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a480738653 box11439_6_gram47_run32_eq (box11439_6_gram47_run64_eq))

def box11439_6_gram47 : Tree 12 := .close 66 0x80a6a086a083a06286528052605265a082508520652060a882a6a083865365828052605265a08250852063a860a882a663a48653a04365326432321063a863a4807386536432603263a464536452653263a1657143214250213051203210617276a140a121303210a073617276a16172a052703276a1a271325021505130213061203210
private theorem box11439_6_gram47_checked : box11439_6_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram47_run (by decide +kernel)

def box11439_6_gram45 : Tree 12 := .split 37 0x215021303210a183518381722130321021505183a753875342538172827182302130321082a585a361a3a18381726072215053a882a585a351837083817293a853a882a587a385a3a753 0 5 (89815473589112) box11439_6_gram46 box11439_6_gram47
private theorem box11439_6_gram45_checked : box11439_6_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram45_run box11439_6_gram45_left_eq box11439_6_gram45_right_eq box11439_6_gram46_checked box11439_6_gram47_checked

def box11439_6_gram43 : Tree 12 := .split 7 0x2130321082302130321021505130 3 10 (-183085206186910) box11439_6_gram44 box11439_6_gram45
private theorem box11439_6_gram43_checked : box11439_6_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram43_run box11439_6_gram43_left_eq box11439_6_gram43_right_eq box11439_6_gram44_checked box11439_6_gram45_checked

def box11439_6_gram41 : Tree 12 := .split 1 0x8753 0 5 (66565018421401) box11439_6_gram42 box11439_6_gram43
private theorem box11439_6_gram41_checked : box11439_6_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram40_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram41_run box11439_6_gram41_left_eq box11439_6_gram41_right_eq box11439_6_gram42_checked box11439_6_gram43_checked

private def box11439_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram40_right.bind (run row11439Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box11439_6_gram48_run0 : Option (Grid 12) := box11439_6_gram48_run0Rows.map Grid.ofRows
private theorem box11439_6_gram48_run0_eq : (box11439_6_gram40_right.bind (run row11439Orientation.signs 1 0x87a3)) = box11439_6_gram48_run0 := by decide +kernel

private theorem box11439_6_gram48_run : box11439_6_gram40_right.bind (run row11439Orientation.signs 1 0x87a3) = box11439_6_gram48_run0 :=
  box11439_6_gram48_run0_eq

private def box11439_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram48_run0 0 0 0 5 (66565018421401) false).map Grid.toRows)
private def box11439_6_gram48_left : Option (Grid 12) := box11439_6_gram48_leftRows.map Grid.ofRows
private theorem box11439_6_gram48_left_eq : splitChild? row11439Orientation.signs box11439_6_gram48_run0 0 0 0 5 (66565018421401) false = box11439_6_gram48_left := by decide +kernel

private def box11439_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram48_run0 0 0 0 5 (66565018421401) true).map Grid.toRows)
private def box11439_6_gram48_right : Option (Grid 12) := box11439_6_gram48_rightRows.map Grid.ofRows
private theorem box11439_6_gram48_right_eq : splitChild? row11439Orientation.signs box11439_6_gram48_run0 0 0 0 5 (66565018421401) true = box11439_6_gram48_right := by decide +kernel

private def box11439_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram48_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_6_gram49_run0 : Option (Grid 12) := box11439_6_gram49_run0Rows.map Grid.ofRows
private theorem box11439_6_gram49_run0_eq : (box11439_6_gram48_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_6_gram49_run0 := by decide +kernel

private theorem box11439_6_gram49_run : box11439_6_gram48_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_6_gram49_run0 :=
  box11439_6_gram49_run0_eq

def box11439_6_gram49 : Tree 12 := .close 3 0x312021505130
private theorem box11439_6_gram49_checked : box11439_6_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram49_run (by decide +kernel)

private def box11439_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram48_right.bind (run row11439Orientation.signs 10 0x8230213051203210213032102130321021505130))).map Grid.toRows)
private def box11439_6_gram50_run0 : Option (Grid 12) := box11439_6_gram50_run0Rows.map Grid.ofRows
private theorem box11439_6_gram50_run0_eq : (box11439_6_gram48_right.bind (run row11439Orientation.signs 10 0x8230213051203210213032102130321021505130)) = box11439_6_gram50_run0 := by decide +kernel

private theorem box11439_6_gram50_run : box11439_6_gram48_right.bind (run row11439Orientation.signs 10 0x8230213051203210213032102130321021505130) = box11439_6_gram50_run0 :=
  box11439_6_gram50_run0_eq

private def box11439_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram50_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
private def box11439_6_gram50_left : Option (Grid 12) := box11439_6_gram50_leftRows.map Grid.ofRows
private theorem box11439_6_gram50_left_eq : splitChild? row11439Orientation.signs box11439_6_gram50_run0 0 0 3 5 (-43352836386112) false = box11439_6_gram50_left := by decide +kernel

private def box11439_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram50_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
private def box11439_6_gram50_right : Option (Grid 12) := box11439_6_gram50_rightRows.map Grid.ofRows
private theorem box11439_6_gram50_right_eq : splitChild? row11439Orientation.signs box11439_6_gram50_run0 0 0 3 5 (-43352836386112) true = box11439_6_gram50_right := by decide +kernel

private def box11439_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram50_left.bind (run row11439Orientation.signs 5 0x8172875382a585a37053))).map Grid.toRows)
private def box11439_6_gram51_run0 : Option (Grid 12) := box11439_6_gram51_run0Rows.map Grid.ofRows
private theorem box11439_6_gram51_run0_eq : (box11439_6_gram50_left.bind (run row11439Orientation.signs 5 0x8172875382a585a37053)) = box11439_6_gram51_run0 := by decide +kernel

private theorem box11439_6_gram51_run : box11439_6_gram50_left.bind (run row11439Orientation.signs 5 0x8172875382a585a37053) = box11439_6_gram51_run0 :=
  box11439_6_gram51_run0_eq

private def box11439_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram51_run0 0 0 3 10 (-136507749586644) false).map Grid.toRows)
private def box11439_6_gram51_left : Option (Grid 12) := box11439_6_gram51_leftRows.map Grid.ofRows
private theorem box11439_6_gram51_left_eq : splitChild? row11439Orientation.signs box11439_6_gram51_run0 0 0 3 10 (-136507749586644) false = box11439_6_gram51_left := by decide +kernel

private def box11439_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_6_gram51_run0 0 0 3 10 (-136507749586644) true).map Grid.toRows)
private def box11439_6_gram51_right : Option (Grid 12) := box11439_6_gram51_rightRows.map Grid.ofRows
private theorem box11439_6_gram51_right_eq : splitChild? row11439Orientation.signs box11439_6_gram51_run0 0 0 3 10 (-136507749586644) true = box11439_6_gram51_right := by decide +kernel

private def box11439_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram51_left.bind (run row11439Orientation.signs 32 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a140a1432140212130612042103210a183a25342536372817240a12130321032a5a07361726072a052a2712150a183518370838753817293a882a587a385a3a753))).map Grid.toRows)
private def box11439_6_gram52_run0 : Option (Grid 12) := box11439_6_gram52_run0Rows.map Grid.ofRows
private theorem box11439_6_gram52_run0_eq : (box11439_6_gram51_left.bind (run row11439Orientation.signs 32 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a140a1432140212130612042103210a183a25342536372817240a12130321032a5a07361726072a052a2712150a183518370838753817293a882a587a385a3a753)) = box11439_6_gram52_run0 := by decide +kernel

private def box11439_6_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram52_run0.bind (run row11439Orientation.signs 32 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a1))).map Grid.toRows)
private def box11439_6_gram52_run32 : Option (Grid 12) := box11439_6_gram52_run32Rows.map Grid.ofRows
private theorem box11439_6_gram52_run32_eq : (box11439_6_gram52_run0.bind (run row11439Orientation.signs 32 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a1)) = box11439_6_gram52_run32 := by decide +kernel

private def box11439_6_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram52_run32.bind (run row11439Orientation.signs 16 0x92639643924393829642643263a142a18231432161a02130321063a860a892b6))).map Grid.toRows)
private def box11439_6_gram52_run64 : Option (Grid 12) := box11439_6_gram52_run64Rows.map Grid.ofRows
private theorem box11439_6_gram52_run64_eq : (box11439_6_gram52_run32.bind (run row11439Orientation.signs 16 0x92639643924393829642643263a142a18231432161a02130321063a860a892b6)) = box11439_6_gram52_run64 := by decide +kernel

private theorem box11439_6_gram52_run : box11439_6_gram51_left.bind (run row11439Orientation.signs 80 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a140a1432140212130612042103210a183a25342536372817240a12130321032a5a07361726072a052a2712150a183518370838753817293a882a587a385a3a753) = box11439_6_gram52_run64 :=
  run_from_eq row11439Orientation.signs 32 48 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a140a1432140212130612042103210a183a25342536372817240a12130321032a5a07361726072a052a2712150a183518370838753817293a882a587a385a3a753 box11439_6_gram52_run0_eq (run_from_eq row11439Orientation.signs 32 16 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a1 box11439_6_gram52_run32_eq (box11439_6_gram52_run64_eq))

def box11439_6_gram52 : Tree 12 := .close 80 0x92639643924393829642643263a142a18231432161a02130321063a860a892b682a6b27686a421a4a453a2539243a04361a26172a142a0426432713263a142a19241a421432184a021306420421032108073a2539143a0436172a142703276a140a1432140212130612042103210a183a25342536372817240a12130321032a5a07361726072a052a2712150a183518370838753817293a882a587a385a3a753
private theorem box11439_6_gram52_checked : box11439_6_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram51_left = true :=
  Tree.checkToFrom_close_eq box11439_6_gram52_run (by decide +kernel)

private def box11439_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram51_right.bind (run row11439Orientation.signs 22 0x10a3a152a0525132a2715021215021305120321032a5a18351838172a271213082a532a585a3a183a273a753))).map Grid.toRows)
private def box11439_6_gram53_run0 : Option (Grid 12) := box11439_6_gram53_run0Rows.map Grid.ofRows
private theorem box11439_6_gram53_run0_eq : (box11439_6_gram51_right.bind (run row11439Orientation.signs 22 0x10a3a152a0525132a2715021215021305120321032a5a18351838172a271213082a532a585a3a183a273a753)) = box11439_6_gram53_run0 := by decide +kernel

private theorem box11439_6_gram53_run : box11439_6_gram51_right.bind (run row11439Orientation.signs 22 0x10a3a152a0525132a2715021215021305120321032a5a18351838172a271213082a532a585a3a183a273a753) = box11439_6_gram53_run0 :=
  box11439_6_gram53_run0_eq

def box11439_6_gram53 : Tree 12 := .close 22 0x10a3a152a0525132a2715021215021305120321032a5a18351838172a271213082a532a585a3a183a273a753
private theorem box11439_6_gram53_checked : box11439_6_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram51_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram53_run (by decide +kernel)

def box11439_6_gram51 : Tree 12 := .split 5 0x8172875382a585a37053 3 10 (-136507749586644) box11439_6_gram52 box11439_6_gram53
private theorem box11439_6_gram51_checked : box11439_6_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box11439_6_gram51_run box11439_6_gram51_left_eq box11439_6_gram51_right_eq box11439_6_gram52_checked box11439_6_gram53_checked

private def box11439_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram50_right.bind (run row11439Orientation.signs 32 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3a183a753a2537253425365a281726172a352a152a05243212130432051203210a25372534253425021303210a27676a582a5327585a3a7538753405121505130))).map Grid.toRows)
private def box11439_6_gram54_run0 : Option (Grid 12) := box11439_6_gram54_run0Rows.map Grid.ofRows
private theorem box11439_6_gram54_run0_eq : (box11439_6_gram50_right.bind (run row11439Orientation.signs 32 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3a183a753a2537253425365a281726172a352a152a05243212130432051203210a25372534253425021303210a27676a582a5327585a3a7538753405121505130)) = box11439_6_gram54_run0 := by decide +kernel

private def box11439_6_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram54_run0.bind (run row11439Orientation.signs 32 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3))).map Grid.toRows)
private def box11439_6_gram54_run32 : Option (Grid 12) := box11439_6_gram54_run32Rows.map Grid.ofRows
private theorem box11439_6_gram54_run32_eq : (box11439_6_gram54_run0.bind (run row11439Orientation.signs 32 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3)) = box11439_6_gram54_run32 := by decide +kernel

private def box11439_6_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram54_run32.bind (run row11439Orientation.signs 32 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a8))).map Grid.toRows)
private def box11439_6_gram54_run64 : Option (Grid 12) := box11439_6_gram54_run64Rows.map Grid.ofRows
private theorem box11439_6_gram54_run64_eq : (box11439_6_gram54_run32.bind (run row11439Orientation.signs 32 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a8)) = box11439_6_gram54_run64 := by decide +kernel

private def box11439_6_gram54_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_6_gram54_run64.bind (run row11439Orientation.signs 13 0x61546493518396539543938261728532653276a1823161a03240))).map Grid.toRows)
private def box11439_6_gram54_run96 : Option (Grid 12) := box11439_6_gram54_run96Rows.map Grid.ofRows
private theorem box11439_6_gram54_run96_eq : (box11439_6_gram54_run64.bind (run row11439Orientation.signs 13 0x61546493518396539543938261728532653276a1823161a03240)) = box11439_6_gram54_run96 := by decide +kernel

private theorem box11439_6_gram54_run : box11439_6_gram50_right.bind (run row11439Orientation.signs 109 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3a183a753a2537253425365a281726172a352a152a05243212130432051203210a25372534253425021303210a27676a582a5327585a3a7538753405121505130) = box11439_6_gram54_run96 :=
  run_from_eq row11439Orientation.signs 32 77 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3a183a753a2537253425365a281726172a352a152a05243212130432051203210a25372534253425021303210a27676a582a5327585a3a7538753405121505130 box11439_6_gram54_run0_eq (run_from_eq row11439Orientation.signs 32 45 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3 box11439_6_gram54_run32_eq (run_from_eq row11439Orientation.signs 32 13 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a8 box11439_6_gram54_run64_eq (box11439_6_gram54_run96_eq)))

def box11439_6_gram54 : Tree 12 := .close 109 0x61546493518396539543938261728532653276a1823161a0324063a860a892b682a6b27663a57183a75386537253425340539243a04365a263726172a35265326432813276a192418231432187a085a064a061a02130321093a863a860a882a6a183a7538653425340539143a04361a2817261726452a352a15265327132703276a140a14321213061205120321063a582a56085637587a385a3a183a753a2537253425365a281726172a352a152a05243212130432051203210a25372534253425021303210a27676a582a5327585a3a7538753405121505130
private theorem box11439_6_gram54_checked : box11439_6_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box11439_6_gram54_run (by decide +kernel)

def box11439_6_gram50 : Tree 12 := .split 10 0x8230213051203210213032102130321021505130 3 5 (-43352836386112) box11439_6_gram51 box11439_6_gram54
private theorem box11439_6_gram50_checked : box11439_6_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram50_run box11439_6_gram50_left_eq box11439_6_gram50_right_eq box11439_6_gram51_checked box11439_6_gram54_checked

def box11439_6_gram48 : Tree 12 := .split 1 0x87a3 0 5 (66565018421401) box11439_6_gram49 box11439_6_gram50
private theorem box11439_6_gram48_checked : box11439_6_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram40_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram48_run box11439_6_gram48_left_eq box11439_6_gram48_right_eq box11439_6_gram49_checked box11439_6_gram50_checked

def box11439_6_gram40 : Tree 12 := .split 0 0x0 3 10 (-159796477886777) box11439_6_gram41 box11439_6_gram48
theorem box11439_6_gram40_checked : box11439_6_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box11439_6_gram40_run box11439_6_gram40_left_eq box11439_6_gram40_right_eq box11439_6_gram41_checked box11439_6_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
