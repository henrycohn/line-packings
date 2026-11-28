module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box08.Bounds

/-! # Gram checks for row 11439 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_8_gram30_run : box11439_8_gram6_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram6_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram6_right

private def box11439_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram6_right 0 0 3 10 (-160892363325204) false).map Grid.toRows)
private def box11439_8_gram30_left : Option (Grid 12) := box11439_8_gram30_leftRows.map Grid.ofRows
private theorem box11439_8_gram30_left_eq : splitChild? row11439Orientation.signs box11439_8_gram6_right 0 0 3 10 (-160892363325204) false = box11439_8_gram30_left := by decide +kernel

private def box11439_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram6_right 0 0 3 10 (-160892363325204) true).map Grid.toRows)
private def box11439_8_gram30_right : Option (Grid 12) := box11439_8_gram30_rightRows.map Grid.ofRows
private theorem box11439_8_gram30_right_eq : splitChild? row11439Orientation.signs box11439_8_gram6_right 0 0 3 10 (-160892363325204) true = box11439_8_gram30_right := by decide +kernel

private def box11439_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram30_left.bind (run row11439Orientation.signs 1 0x8753))).map Grid.toRows)
private def box11439_8_gram31_run0 : Option (Grid 12) := box11439_8_gram31_run0Rows.map Grid.ofRows
private theorem box11439_8_gram31_run0_eq : (box11439_8_gram30_left.bind (run row11439Orientation.signs 1 0x8753)) = box11439_8_gram31_run0 := by decide +kernel

private theorem box11439_8_gram31_run : box11439_8_gram30_left.bind (run row11439Orientation.signs 1 0x8753) = box11439_8_gram31_run0 :=
  box11439_8_gram31_run0_eq

private def box11439_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram31_run0 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram31_left : Option (Grid 12) := box11439_8_gram31_leftRows.map Grid.ofRows
private theorem box11439_8_gram31_left_eq : splitChild? row11439Orientation.signs box11439_8_gram31_run0 0 0 0 5 (67768221606021) false = box11439_8_gram31_left := by decide +kernel

private def box11439_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram31_run0 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram31_right : Option (Grid 12) := box11439_8_gram31_rightRows.map Grid.ofRows
private theorem box11439_8_gram31_right_eq : splitChild? row11439Orientation.signs box11439_8_gram31_run0 0 0 0 5 (67768221606021) true = box11439_8_gram31_right := by decide +kernel

private def box11439_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram31_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_8_gram32_run0 : Option (Grid 12) := box11439_8_gram32_run0Rows.map Grid.ofRows
private theorem box11439_8_gram32_run0_eq : (box11439_8_gram31_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_8_gram32_run0 := by decide +kernel

private theorem box11439_8_gram32_run : box11439_8_gram31_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_8_gram32_run0 :=
  box11439_8_gram32_run0_eq

def box11439_8_gram32 : Tree 12 := .close 3 0x312021505130
private theorem box11439_8_gram32_checked : box11439_8_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram32_run (by decide +kernel)

private def box11439_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram31_right.bind (run row11439Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11439_8_gram33_run0 : Option (Grid 12) := box11439_8_gram33_run0Rows.map Grid.ofRows
private theorem box11439_8_gram33_run0_eq : (box11439_8_gram31_right.bind (run row11439Orientation.signs 1 0x5130)) = box11439_8_gram33_run0 := by decide +kernel

private theorem box11439_8_gram33_run : box11439_8_gram31_right.bind (run row11439Orientation.signs 1 0x5130) = box11439_8_gram33_run0 :=
  box11439_8_gram33_run0_eq

private def box11439_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram33_run0 0 0 3 10 (-184002584813056) false).map Grid.toRows)
private def box11439_8_gram33_left : Option (Grid 12) := box11439_8_gram33_leftRows.map Grid.ofRows
private theorem box11439_8_gram33_left_eq : splitChild? row11439Orientation.signs box11439_8_gram33_run0 0 0 3 10 (-184002584813056) false = box11439_8_gram33_left := by decide +kernel

private def box11439_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram33_run0 0 0 3 10 (-184002584813056) true).map Grid.toRows)
private def box11439_8_gram33_right : Option (Grid 12) := box11439_8_gram33_rightRows.map Grid.ofRows
private theorem box11439_8_gram33_right_eq : splitChild? row11439Orientation.signs box11439_8_gram33_run0 0 0 3 10 (-184002584813056) true = box11439_8_gram33_right := by decide +kernel

private def box11439_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram33_left.bind (run row11439Orientation.signs 8 0xa076a75353a885a353a885a787a3a753))).map Grid.toRows)
private def box11439_8_gram34_run0 : Option (Grid 12) := box11439_8_gram34_run0Rows.map Grid.ofRows
private theorem box11439_8_gram34_run0_eq : (box11439_8_gram33_left.bind (run row11439Orientation.signs 8 0xa076a75353a885a353a885a787a3a753)) = box11439_8_gram34_run0 := by decide +kernel

private theorem box11439_8_gram34_run : box11439_8_gram33_left.bind (run row11439Orientation.signs 8 0xa076a75353a885a353a885a787a3a753) = box11439_8_gram34_run0 :=
  box11439_8_gram34_run0_eq

def box11439_8_gram34 : Tree 12 := .close 8 0xa076a75353a885a353a885a787a3a753
private theorem box11439_8_gram34_checked : box11439_8_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram34_run (by decide +kernel)

private def box11439_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram33_right.bind (run row11439Orientation.signs 16 0x21502130321021303210607282a585a3708393a853a8a27676a587a385a3a753))).map Grid.toRows)
private def box11439_8_gram35_run0 : Option (Grid 12) := box11439_8_gram35_run0Rows.map Grid.ofRows
private theorem box11439_8_gram35_run0_eq : (box11439_8_gram33_right.bind (run row11439Orientation.signs 16 0x21502130321021303210607282a585a3708393a853a8a27676a587a385a3a753)) = box11439_8_gram35_run0 := by decide +kernel

private theorem box11439_8_gram35_run : box11439_8_gram33_right.bind (run row11439Orientation.signs 16 0x21502130321021303210607282a585a3708393a853a8a27676a587a385a3a753) = box11439_8_gram35_run0 :=
  box11439_8_gram35_run0_eq

private def box11439_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram35_run0 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11439_8_gram35_left : Option (Grid 12) := box11439_8_gram35_leftRows.map Grid.ofRows
private theorem box11439_8_gram35_left_eq : splitChild? row11439Orientation.signs box11439_8_gram35_run0 0 0 0 5 (90536815209986) false = box11439_8_gram35_left := by decide +kernel

private def box11439_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram35_run0 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11439_8_gram35_right : Option (Grid 12) := box11439_8_gram35_rightRows.map Grid.ofRows
private theorem box11439_8_gram35_right_eq : splitChild? row11439Orientation.signs box11439_8_gram35_run0 0 0 0 5 (90536815209986) true = box11439_8_gram35_right := by decide +kernel

private def box11439_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram35_left.bind (run row11439Orientation.signs 32 0xa6828672873276a1a251823121507230713021305120321082a65183a7538653705361a263726172a152653276a163a1213053205120321085a3a183a753a25381726172713276a182302130532061203210a1836172815021505130213051203210))).map Grid.toRows)
private def box11439_8_gram36_run0 : Option (Grid 12) := box11439_8_gram36_run0Rows.map Grid.ofRows
private theorem box11439_8_gram36_run0_eq : (box11439_8_gram35_left.bind (run row11439Orientation.signs 32 0xa6828672873276a1a251823121507230713021305120321082a65183a7538653705361a263726172a152653276a163a1213053205120321085a3a183a753a25381726172713276a182302130532061203210a1836172815021505130213051203210)) = box11439_8_gram36_run0 := by decide +kernel

private def box11439_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram36_run0.bind (run row11439Orientation.signs 17 0xa6828672873276a1a251823121507230713021305120321082a65183a75386537053))).map Grid.toRows)
private def box11439_8_gram36_run32 : Option (Grid 12) := box11439_8_gram36_run32Rows.map Grid.ofRows
private theorem box11439_8_gram36_run32_eq : (box11439_8_gram36_run0.bind (run row11439Orientation.signs 17 0xa6828672873276a1a251823121507230713021305120321082a65183a75386537053)) = box11439_8_gram36_run32 := by decide +kernel

private theorem box11439_8_gram36_run : box11439_8_gram35_left.bind (run row11439Orientation.signs 49 0xa6828672873276a1a251823121507230713021305120321082a65183a7538653705361a263726172a152653276a163a1213053205120321085a3a183a753a25381726172713276a182302130532061203210a1836172815021505130213051203210) = box11439_8_gram36_run32 :=
  run_from_eq row11439Orientation.signs 32 17 0xa6828672873276a1a251823121507230713021305120321082a65183a7538653705361a263726172a152653276a163a1213053205120321085a3a183a753a25381726172713276a182302130532061203210a1836172815021505130213051203210 box11439_8_gram36_run0_eq (box11439_8_gram36_run32_eq)

def box11439_8_gram36 : Tree 12 := .close 49 0xa6828672873276a1a251823121507230713021305120321082a65183a7538653705361a263726172a152653276a163a1213053205120321085a3a183a753a25381726172713276a182302130532061203210a1836172815021505130213051203210
private theorem box11439_8_gram36_checked : box11439_8_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram36_run (by decide +kernel)

private def box11439_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram35_right.bind (run row11439Orientation.signs 32 0x617276a140a16172a14276a1425021303210617276a140a1617276a12130321061a3a183a073a25381726172703276a1a2712130321061a3a18381728230213061203210a0522150513021303210))).map Grid.toRows)
private def box11439_8_gram37_run0 : Option (Grid 12) := box11439_8_gram37_run0Rows.map Grid.ofRows
private theorem box11439_8_gram37_run0_eq : (box11439_8_gram35_right.bind (run row11439Orientation.signs 32 0x617276a140a16172a14276a1425021303210617276a140a1617276a12130321061a3a183a073a25381726172703276a1a2712130321061a3a18381728230213061203210a0522150513021303210)) = box11439_8_gram37_run0 := by decide +kernel

private def box11439_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram37_run0.bind (run row11439Orientation.signs 7 0x617276a140a16172a14276a14250))).map Grid.toRows)
private def box11439_8_gram37_run32 : Option (Grid 12) := box11439_8_gram37_run32Rows.map Grid.ofRows
private theorem box11439_8_gram37_run32_eq : (box11439_8_gram37_run0.bind (run row11439Orientation.signs 7 0x617276a140a16172a14276a14250)) = box11439_8_gram37_run32 := by decide +kernel

private theorem box11439_8_gram37_run : box11439_8_gram35_right.bind (run row11439Orientation.signs 39 0x617276a140a16172a14276a1425021303210617276a140a1617276a12130321061a3a183a073a25381726172703276a1a2712130321061a3a18381728230213061203210a0522150513021303210) = box11439_8_gram37_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0x617276a140a16172a14276a1425021303210617276a140a1617276a12130321061a3a183a073a25381726172703276a1a2712130321061a3a18381728230213061203210a0522150513021303210 box11439_8_gram37_run0_eq (box11439_8_gram37_run32_eq)

private def box11439_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram37_run32 0 0 3 5 (-46976766357063) false).map Grid.toRows)
private def box11439_8_gram37_left : Option (Grid 12) := box11439_8_gram37_leftRows.map Grid.ofRows
private theorem box11439_8_gram37_left_eq : splitChild? row11439Orientation.signs box11439_8_gram37_run32 0 0 3 5 (-46976766357063) false = box11439_8_gram37_left := by decide +kernel

private def box11439_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram37_run32 0 0 3 5 (-46976766357063) true).map Grid.toRows)
private def box11439_8_gram37_right : Option (Grid 12) := box11439_8_gram37_rightRows.map Grid.ofRows
private theorem box11439_8_gram37_right_eq : splitChild? row11439Orientation.signs box11439_8_gram37_run32 0 0 3 5 (-46976766357063) true = box11439_8_gram37_right := by decide +kernel

private def box11439_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram37_left.bind (run row11439Orientation.signs 32 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a082504250215063a860a882a663a4518386538053a0436432603240a143212150213063a485a35183a073a7536453425370536452a142653263a16571432142503250))).map Grid.toRows)
private def box11439_8_gram38_run0 : Option (Grid 12) := box11439_8_gram38_run0Rows.map Grid.ofRows
private theorem box11439_8_gram38_run0_eq : (box11439_8_gram37_left.bind (run row11439Orientation.signs 32 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a082504250215063a860a882a663a4518386538053a0436432603240a143212150213063a485a35183a073a7536453425370536452a142653263a16571432142503250)) = box11439_8_gram38_run0 := by decide +kernel

private def box11439_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram38_run0.bind (run row11439Orientation.signs 32 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a08250))).map Grid.toRows)
private def box11439_8_gram38_run32 : Option (Grid 12) := box11439_8_gram38_run32Rows.map Grid.ofRows
private theorem box11439_8_gram38_run32_eq : (box11439_8_gram38_run0.bind (run row11439Orientation.signs 32 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a08250)) = box11439_8_gram38_run32 := by decide +kernel

private def box11439_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram38_run32.bind (run row11439Orientation.signs 28 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a8))).map Grid.toRows)
private def box11439_8_gram38_run64 : Option (Grid 12) := box11439_8_gram38_run64Rows.map Grid.ofRows
private theorem box11439_8_gram38_run64_eq : (box11439_8_gram38_run32.bind (run row11439Orientation.signs 28 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a8)) = box11439_8_gram38_run64 := by decide +kernel

private theorem box11439_8_gram38_run : box11439_8_gram37_left.bind (run row11439Orientation.signs 92 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a082504250215063a860a882a663a4518386538053a0436432603240a143212150213063a485a35183a073a7536453425370536452a142653263a16571432142503250) = box11439_8_gram38_run64 :=
  run_from_eq row11439Orientation.signs 32 60 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a082504250215063a860a882a663a4518386538053a0436432603240a143212150213063a485a35183a073a7536453425370536452a142653263a16571432142503250 box11439_8_gram38_run0_eq (run_from_eq row11439Orientation.signs 32 28 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a08250 box11439_8_gram38_run32_eq (box11439_8_gram38_run64_eq))

def box11439_8_gram38 : Tree 12 := .close 92 0x3194936491649154615461a36493518395636453964393826352615264328231432165a064a04250813021308520652063205120321060a892b682a6b27651832183a0839243508286528052605276a19241432165a08250615021308520321060a882a6a083865391436152805265326032432165a082504250215063a860a882a663a4518386538053a0436432603240a143212150213063a485a35183a073a7536453425370536452a142653263a16571432142503250
private theorem box11439_8_gram38_checked : box11439_8_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram38_run (by decide +kernel)

private def box11439_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram37_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_8_gram39_run0 : Option (Grid 12) := box11439_8_gram39_run0Rows.map Grid.ofRows
private theorem box11439_8_gram39_run0_eq : (box11439_8_gram37_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_8_gram39_run0 := by decide +kernel

private theorem box11439_8_gram39_run : box11439_8_gram37_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_8_gram39_run0 :=
  box11439_8_gram39_run0_eq

def box11439_8_gram39 : Tree 12 := .close 2 0xa076a753
private theorem box11439_8_gram39_checked : box11439_8_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram39_run (by decide +kernel)

def box11439_8_gram37 : Tree 12 := .split 39 0x617276a140a16172a14276a1425021303210617276a140a1617276a12130321061a3a183a073a25381726172703276a1a2712130321061a3a18381728230213061203210a0522150513021303210 3 5 (-46976766357063) box11439_8_gram38 box11439_8_gram39
private theorem box11439_8_gram37_checked : box11439_8_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram37_run box11439_8_gram37_left_eq box11439_8_gram37_right_eq box11439_8_gram38_checked box11439_8_gram39_checked

def box11439_8_gram35 : Tree 12 := .split 16 0x21502130321021303210607282a585a3708393a853a8a27676a587a385a3a753 0 5 (90536815209986) box11439_8_gram36 box11439_8_gram37
private theorem box11439_8_gram35_checked : box11439_8_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram35_run box11439_8_gram35_left_eq box11439_8_gram35_right_eq box11439_8_gram36_checked box11439_8_gram37_checked

def box11439_8_gram33 : Tree 12 := .split 1 0x5130 3 10 (-184002584813056) box11439_8_gram34 box11439_8_gram35
private theorem box11439_8_gram33_checked : box11439_8_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram33_run box11439_8_gram33_left_eq box11439_8_gram33_right_eq box11439_8_gram34_checked box11439_8_gram35_checked

def box11439_8_gram31 : Tree 12 := .split 1 0x8753 0 5 (67768221606021) box11439_8_gram32 box11439_8_gram33
private theorem box11439_8_gram31_checked : box11439_8_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram31_run box11439_8_gram31_left_eq box11439_8_gram31_right_eq box11439_8_gram32_checked box11439_8_gram33_checked

private theorem box11439_8_gram40_run : box11439_8_gram30_right.bind (run row11439Orientation.signs 0 0x0) = box11439_8_gram30_right :=
  run_from_zero row11439Orientation.signs 0 box11439_8_gram30_right

private def box11439_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram30_right 0 0 0 5 (67768221606021) false).map Grid.toRows)
private def box11439_8_gram40_left : Option (Grid 12) := box11439_8_gram40_leftRows.map Grid.ofRows
private theorem box11439_8_gram40_left_eq : splitChild? row11439Orientation.signs box11439_8_gram30_right 0 0 0 5 (67768221606021) false = box11439_8_gram40_left := by decide +kernel

private def box11439_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram30_right 0 0 0 5 (67768221606021) true).map Grid.toRows)
private def box11439_8_gram40_right : Option (Grid 12) := box11439_8_gram40_rightRows.map Grid.ofRows
private theorem box11439_8_gram40_right_eq : splitChild? row11439Orientation.signs box11439_8_gram30_right 0 0 0 5 (67768221606021) true = box11439_8_gram40_right := by decide +kernel

private def box11439_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram40_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_8_gram41_run0 : Option (Grid 12) := box11439_8_gram41_run0Rows.map Grid.ofRows
private theorem box11439_8_gram41_run0_eq : (box11439_8_gram40_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_8_gram41_run0 := by decide +kernel

private theorem box11439_8_gram41_run : box11439_8_gram40_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_8_gram41_run0 :=
  box11439_8_gram41_run0_eq

def box11439_8_gram41 : Tree 12 := .close 3 0x312021505130
private theorem box11439_8_gram41_checked : box11439_8_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram41_run (by decide +kernel)

private def box11439_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram40_right.bind (run row11439Orientation.signs 11 0x21303210823021303210213032102130321021505130))).map Grid.toRows)
private def box11439_8_gram42_run0 : Option (Grid 12) := box11439_8_gram42_run0Rows.map Grid.ofRows
private theorem box11439_8_gram42_run0_eq : (box11439_8_gram40_right.bind (run row11439Orientation.signs 11 0x21303210823021303210213032102130321021505130)) = box11439_8_gram42_run0 := by decide +kernel

private theorem box11439_8_gram42_run : box11439_8_gram40_right.bind (run row11439Orientation.signs 11 0x21303210823021303210213032102130321021505130) = box11439_8_gram42_run0 :=
  box11439_8_gram42_run0_eq

private def box11439_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram42_run0 0 0 3 5 (-45341255885944) false).map Grid.toRows)
private def box11439_8_gram42_left : Option (Grid 12) := box11439_8_gram42_leftRows.map Grid.ofRows
private theorem box11439_8_gram42_left_eq : splitChild? row11439Orientation.signs box11439_8_gram42_run0 0 0 3 5 (-45341255885944) false = box11439_8_gram42_left := by decide +kernel

private def box11439_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram42_run0 0 0 3 5 (-45341255885944) true).map Grid.toRows)
private def box11439_8_gram42_right : Option (Grid 12) := box11439_8_gram42_rightRows.map Grid.ofRows
private theorem box11439_8_gram42_right_eq : splitChild? row11439Orientation.signs box11439_8_gram42_run0 0 0 3 5 (-45341255885944) true = box11439_8_gram42_right := by decide +kernel

private def box11439_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram42_left.bind (run row11439Orientation.signs 2 0x87537053))).map Grid.toRows)
private def box11439_8_gram43_run0 : Option (Grid 12) := box11439_8_gram43_run0Rows.map Grid.ofRows
private theorem box11439_8_gram43_run0_eq : (box11439_8_gram42_left.bind (run row11439Orientation.signs 2 0x87537053)) = box11439_8_gram43_run0 := by decide +kernel

private theorem box11439_8_gram43_run : box11439_8_gram42_left.bind (run row11439Orientation.signs 2 0x87537053) = box11439_8_gram43_run0 :=
  box11439_8_gram43_run0_eq

private def box11439_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram43_run0 0 0 3 10 (-137782141837352) false).map Grid.toRows)
private def box11439_8_gram43_left : Option (Grid 12) := box11439_8_gram43_leftRows.map Grid.ofRows
private theorem box11439_8_gram43_left_eq : splitChild? row11439Orientation.signs box11439_8_gram43_run0 0 0 3 10 (-137782141837352) false = box11439_8_gram43_left := by decide +kernel

private def box11439_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram43_run0 0 0 3 10 (-137782141837352) true).map Grid.toRows)
private def box11439_8_gram43_right : Option (Grid 12) := box11439_8_gram43_rightRows.map Grid.ofRows
private theorem box11439_8_gram43_right_eq : splitChild? row11439Orientation.signs box11439_8_gram43_run0 0 0 3 10 (-137782141837352) true = box11439_8_gram43_right := by decide +kernel

private def box11439_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram43_left.bind (run row11439Orientation.signs 32 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130321063a5a183a073425365a28172a05270322150213032105183a2538172215082302130321051838172a2712150a183518370838753817282a587a385a3a753))).map Grid.toRows)
private def box11439_8_gram44_run0 : Option (Grid 12) := box11439_8_gram44_run0Rows.map Grid.ofRows
private theorem box11439_8_gram44_run0_eq : (box11439_8_gram43_left.bind (run row11439Orientation.signs 32 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130321063a5a183a073425365a28172a05270322150213032105183a2538172215082302130321051838172a2712150a183518370838753817282a587a385a3a753)) = box11439_8_gram44_run0 := by decide +kernel

private def box11439_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram44_run0.bind (run row11439Orientation.signs 32 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130))).map Grid.toRows)
private def box11439_8_gram44_run32 : Option (Grid 12) := box11439_8_gram44_run32Rows.map Grid.ofRows
private theorem box11439_8_gram44_run32_eq : (box11439_8_gram44_run0.bind (run row11439Orientation.signs 32 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130)) = box11439_8_gram44_run32 := by decide +kernel

private def box11439_8_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram44_run32.bind (run row11439Orientation.signs 4 0x63a882a663a48653))).map Grid.toRows)
private def box11439_8_gram44_run64 : Option (Grid 12) := box11439_8_gram44_run64Rows.map Grid.ofRows
private theorem box11439_8_gram44_run64_eq : (box11439_8_gram44_run32.bind (run row11439Orientation.signs 4 0x63a882a663a48653)) = box11439_8_gram44_run64 := by decide +kernel

private theorem box11439_8_gram44_run : box11439_8_gram43_left.bind (run row11439Orientation.signs 68 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130321063a5a183a073425365a28172a05270322150213032105183a2538172215082302130321051838172a2712150a183518370838753817282a587a385a3a753) = box11439_8_gram44_run64 :=
  run_from_eq row11439Orientation.signs 32 36 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130321063a5a183a073425365a28172a05270322150213032105183a2538172215082302130321051838172a2712150a183518370838753817282a587a385a3a753 box11439_8_gram44_run0_eq (run_from_eq row11439Orientation.signs 32 4 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130 box11439_8_gram44_run32_eq (box11439_8_gram44_run64_eq))

private def box11439_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram44_run64 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11439_8_gram44_left : Option (Grid 12) := box11439_8_gram44_leftRows.map Grid.ofRows
private theorem box11439_8_gram44_left_eq : splitChild? row11439Orientation.signs box11439_8_gram44_run64 0 0 0 5 (90536815209986) false = box11439_8_gram44_left := by decide +kernel

private def box11439_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram44_run64 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11439_8_gram44_right : Option (Grid 12) := box11439_8_gram44_rightRows.map Grid.ofRows
private theorem box11439_8_gram44_right_eq : splitChild? row11439Orientation.signs box11439_8_gram44_run64 0 0 0 5 (90536815209986) true = box11439_8_gram44_right := by decide +kernel

private def box11439_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram44_left.bind (run row11439Orientation.signs 5 0x312032a5532032102150))).map Grid.toRows)
private def box11439_8_gram45_run0 : Option (Grid 12) := box11439_8_gram45_run0Rows.map Grid.ofRows
private theorem box11439_8_gram45_run0_eq : (box11439_8_gram44_left.bind (run row11439Orientation.signs 5 0x312032a5532032102150)) = box11439_8_gram45_run0 := by decide +kernel

private theorem box11439_8_gram45_run : box11439_8_gram44_left.bind (run row11439Orientation.signs 5 0x312032a5532032102150) = box11439_8_gram45_run0 :=
  box11439_8_gram45_run0_eq

def box11439_8_gram45 : Tree 12 := .close 5 0x312032a5532032102150
private theorem box11439_8_gram45_checked : box11439_8_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram45_run (by decide +kernel)

private def box11439_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram44_right.bind (run row11439Orientation.signs 26 0xa083a0628052605265a060a882a680a6a08386528052605285a065a0825060a882a660a58653a053a043a0528052653282503250))).map Grid.toRows)
private def box11439_8_gram46_run0 : Option (Grid 12) := box11439_8_gram46_run0Rows.map Grid.ofRows
private theorem box11439_8_gram46_run0_eq : (box11439_8_gram44_right.bind (run row11439Orientation.signs 26 0xa083a0628052605265a060a882a680a6a08386528052605285a065a0825060a882a660a58653a053a043a0528052653282503250)) = box11439_8_gram46_run0 := by decide +kernel

private theorem box11439_8_gram46_run : box11439_8_gram44_right.bind (run row11439Orientation.signs 26 0xa083a0628052605265a060a882a680a6a08386528052605285a065a0825060a882a660a58653a053a043a0528052653282503250) = box11439_8_gram46_run0 :=
  box11439_8_gram46_run0_eq

def box11439_8_gram46 : Tree 12 := .close 26 0xa083a0628052605265a060a882a680a6a08386528052605285a065a0825060a882a660a58653a053a043a0528052653282503250
private theorem box11439_8_gram46_checked : box11439_8_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram44_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram46_run (by decide +kernel)

def box11439_8_gram44 : Tree 12 := .split 68 0x63a882a663a486536532643263a863a48653425365326432432163a863a48653425365326432321063a863a48653643263a464324321425364526532432121304210321040a12130321063a5a183a073425365a28172a05270322150213032105183a2538172215082302130321051838172a2712150a183518370838753817282a587a385a3a753 0 5 (90536815209986) box11439_8_gram45 box11439_8_gram46
private theorem box11439_8_gram44_checked : box11439_8_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram44_run box11439_8_gram44_left_eq box11439_8_gram44_right_eq box11439_8_gram45_checked box11439_8_gram46_checked

private def box11439_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram43_right.bind (run row11439Orientation.signs 29 0x107371a2a15251327032a27121507230a1302130321032a5a1835183a0738172a052a2712150a183518370838753817282a587a385a3a273a753))).map Grid.toRows)
private def box11439_8_gram47_run0 : Option (Grid 12) := box11439_8_gram47_run0Rows.map Grid.ofRows
private theorem box11439_8_gram47_run0_eq : (box11439_8_gram43_right.bind (run row11439Orientation.signs 29 0x107371a2a15251327032a27121507230a1302130321032a5a1835183a0738172a052a2712150a183518370838753817282a587a385a3a273a753)) = box11439_8_gram47_run0 := by decide +kernel

private theorem box11439_8_gram47_run : box11439_8_gram43_right.bind (run row11439Orientation.signs 29 0x107371a2a15251327032a27121507230a1302130321032a5a1835183a0738172a052a2712150a183518370838753817282a587a385a3a273a753) = box11439_8_gram47_run0 :=
  box11439_8_gram47_run0_eq

def box11439_8_gram47 : Tree 12 := .close 29 0x107371a2a15251327032a27121507230a1302130321032a5a1835183a0738172a052a2712150a183518370838753817282a587a385a3a273a753
private theorem box11439_8_gram47_checked : box11439_8_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram47_run (by decide +kernel)

def box11439_8_gram43 : Tree 12 := .split 2 0x87537053 3 10 (-137782141837352) box11439_8_gram44 box11439_8_gram47
private theorem box11439_8_gram43_checked : box11439_8_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box11439_8_gram43_run box11439_8_gram43_left_eq box11439_8_gram43_right_eq box11439_8_gram44_checked box11439_8_gram47_checked

private def box11439_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram42_right.bind (run row11439Orientation.signs 32 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253a053a043653240314321213063a563754253a052653243214310321063a5637565a242514051213051203210a253823021303210a27676a585a3a75321505130))).map Grid.toRows)
private def box11439_8_gram48_run0 : Option (Grid 12) := box11439_8_gram48_run0Rows.map Grid.ofRows
private theorem box11439_8_gram48_run0_eq : (box11439_8_gram42_right.bind (run row11439Orientation.signs 32 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253a053a043653240314321213063a563754253a052653243214310321063a5637565a242514051213051203210a253823021303210a27676a585a3a75321505130)) = box11439_8_gram48_run0 := by decide +kernel

private def box11439_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram48_run0.bind (run row11439Orientation.signs 27 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253))).map Grid.toRows)
private def box11439_8_gram48_run32 : Option (Grid 12) := box11439_8_gram48_run32Rows.map Grid.ofRows
private theorem box11439_8_gram48_run32_eq : (box11439_8_gram48_run0.bind (run row11439Orientation.signs 27 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253)) = box11439_8_gram48_run32 := by decide +kernel

private theorem box11439_8_gram48_run : box11439_8_gram42_right.bind (run row11439Orientation.signs 59 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253a053a043653240314321213063a563754253a052653243214310321063a5637565a242514051213051203210a253823021303210a27676a585a3a75321505130) = box11439_8_gram48_run32 :=
  run_from_eq row11439Orientation.signs 32 27 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253a053a043653240314321213063a563754253a052653243214310321063a5637565a242514051213051203210a253823021303210a27676a585a3a75321505130 box11439_8_gram48_run0_eq (box11439_8_gram48_run32_eq)

private def box11439_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram48_run32 0 0 0 5 (90536815209986) false).map Grid.toRows)
private def box11439_8_gram48_left : Option (Grid 12) := box11439_8_gram48_leftRows.map Grid.ofRows
private theorem box11439_8_gram48_left_eq : splitChild? row11439Orientation.signs box11439_8_gram48_run32 0 0 0 5 (90536815209986) false = box11439_8_gram48_left := by decide +kernel

private def box11439_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_8_gram48_run32 0 0 0 5 (90536815209986) true).map Grid.toRows)
private def box11439_8_gram48_right : Option (Grid 12) := box11439_8_gram48_rightRows.map Grid.ofRows
private theorem box11439_8_gram48_right_eq : splitChild? row11439Orientation.signs box11439_8_gram48_run32 0 0 0 5 (90536815209986) true = box11439_8_gram48_right := by decide +kernel

private def box11439_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram48_left.bind (run row11439Orientation.signs 3 0x503151305120))).map Grid.toRows)
private def box11439_8_gram49_run0 : Option (Grid 12) := box11439_8_gram49_run0Rows.map Grid.ofRows
private theorem box11439_8_gram49_run0_eq : (box11439_8_gram48_left.bind (run row11439Orientation.signs 3 0x503151305120)) = box11439_8_gram49_run0 := by decide +kernel

private theorem box11439_8_gram49_run : box11439_8_gram48_left.bind (run row11439Orientation.signs 3 0x503151305120) = box11439_8_gram49_run0 :=
  box11439_8_gram49_run0_eq

def box11439_8_gram49 : Tree 12 := .close 3 0x503151305120
private theorem box11439_8_gram49_checked : box11439_8_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box11439_8_gram49_run (by decide +kernel)

private def box11439_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_8_gram48_right.bind (run row11439Orientation.signs 22 0x60535362506263526052653265a06320321060a860a5a083a352a05280526532825032502150513021303210))).map Grid.toRows)
private def box11439_8_gram50_run0 : Option (Grid 12) := box11439_8_gram50_run0Rows.map Grid.ofRows
private theorem box11439_8_gram50_run0_eq : (box11439_8_gram48_right.bind (run row11439Orientation.signs 22 0x60535362506263526052653265a06320321060a860a5a083a352a05280526532825032502150513021303210)) = box11439_8_gram50_run0 := by decide +kernel

private theorem box11439_8_gram50_run : box11439_8_gram48_right.bind (run row11439Orientation.signs 22 0x60535362506263526052653265a06320321060a860a5a083a352a05280526532825032502150513021303210) = box11439_8_gram50_run0 :=
  box11439_8_gram50_run0_eq

def box11439_8_gram50 : Tree 12 := .close 22 0x60535362506263526052653265a06320321060a860a5a083a352a05280526532825032502150513021303210
private theorem box11439_8_gram50_checked : box11439_8_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box11439_8_gram50_run (by decide +kernel)

def box11439_8_gram48 : Tree 12 := .split 59 0x63a882a6865363a5a352653285a0213063a88653a0436532321063a863a586534053a3526532432185a02130321063a863a586534253a053a043653240314321213063a563754253a052653243214310321063a5637565a242514051213051203210a253823021303210a27676a585a3a75321505130 0 5 (90536815209986) box11439_8_gram49 box11439_8_gram50
private theorem box11439_8_gram48_checked : box11439_8_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram48_run box11439_8_gram48_left_eq box11439_8_gram48_right_eq box11439_8_gram49_checked box11439_8_gram50_checked

def box11439_8_gram42 : Tree 12 := .split 11 0x21303210823021303210213032102130321021505130 3 5 (-45341255885944) box11439_8_gram43 box11439_8_gram48
private theorem box11439_8_gram42_checked : box11439_8_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram42_run box11439_8_gram42_left_eq box11439_8_gram42_right_eq box11439_8_gram43_checked box11439_8_gram48_checked

def box11439_8_gram40 : Tree 12 := .split 0 0x0 0 5 (67768221606021) box11439_8_gram41 box11439_8_gram42
private theorem box11439_8_gram40_checked : box11439_8_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram40_run box11439_8_gram40_left_eq box11439_8_gram40_right_eq box11439_8_gram41_checked box11439_8_gram42_checked

def box11439_8_gram30 : Tree 12 := .split 0 0x0 3 10 (-160892363325204) box11439_8_gram31 box11439_8_gram40
theorem box11439_8_gram30_checked : box11439_8_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box11439_8_gram30_run box11439_8_gram30_left_eq box11439_8_gram30_right_eq box11439_8_gram31_checked box11439_8_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
