module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box13.Bounds

/-! # Gram checks for row 11439 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_13_gram21_run : box11439_13_gram5_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram5_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram5_right

private def box11439_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram5_right 0 0 0 5 (70745119805688) false).map Grid.toRows)
private def box11439_13_gram21_left : Option (Grid 12) := box11439_13_gram21_leftRows.map Grid.ofRows
private theorem box11439_13_gram21_left_eq : splitChild? row11439Orientation.signs box11439_13_gram5_right 0 0 0 5 (70745119805688) false = box11439_13_gram21_left := by decide +kernel

private def box11439_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram5_right 0 0 0 5 (70745119805688) true).map Grid.toRows)
private def box11439_13_gram21_right : Option (Grid 12) := box11439_13_gram21_rightRows.map Grid.ofRows
private theorem box11439_13_gram21_right_eq : splitChild? row11439Orientation.signs box11439_13_gram5_right 0 0 0 5 (70745119805688) true = box11439_13_gram21_right := by decide +kernel

private def box11439_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram21_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_13_gram22_run0 : Option (Grid 12) := box11439_13_gram22_run0Rows.map Grid.ofRows
private theorem box11439_13_gram22_run0_eq : (box11439_13_gram21_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_13_gram22_run0 := by decide +kernel

private theorem box11439_13_gram22_run : box11439_13_gram21_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_13_gram22_run0 :=
  box11439_13_gram22_run0_eq

def box11439_13_gram22 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_13_gram22_checked : box11439_13_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram22_run (by decide +kernel)

private theorem box11439_13_gram23_run : box11439_13_gram21_right.bind (run row11439Orientation.signs 0 0x0) = box11439_13_gram21_right :=
  run_from_zero row11439Orientation.signs 0 box11439_13_gram21_right

private def box11439_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram21_right 0 0 3 10 (-186300274118918) false).map Grid.toRows)
private def box11439_13_gram23_left : Option (Grid 12) := box11439_13_gram23_leftRows.map Grid.ofRows
private theorem box11439_13_gram23_left_eq : splitChild? row11439Orientation.signs box11439_13_gram21_right 0 0 3 10 (-186300274118918) false = box11439_13_gram23_left := by decide +kernel

private def box11439_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram21_right 0 0 3 10 (-186300274118918) true).map Grid.toRows)
private def box11439_13_gram23_right : Option (Grid 12) := box11439_13_gram23_rightRows.map Grid.ofRows
private theorem box11439_13_gram23_right_eq : splitChild? row11439Orientation.signs box11439_13_gram21_right 0 0 3 10 (-186300274118918) true = box11439_13_gram23_right := by decide +kernel

private def box11439_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram23_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram24_run0 : Option (Grid 12) := box11439_13_gram24_run0Rows.map Grid.ofRows
private theorem box11439_13_gram24_run0_eq : (box11439_13_gram23_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram24_run0 := by decide +kernel

private theorem box11439_13_gram24_run : box11439_13_gram23_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram24_run0 :=
  box11439_13_gram24_run0_eq

def box11439_13_gram24 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram24_checked : box11439_13_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram24_run (by decide +kernel)

private def box11439_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram23_right.bind (run row11439Orientation.signs 12 0x2130a276607232707083a7538753705393a853a887a385a3))).map Grid.toRows)
private def box11439_13_gram25_run0 : Option (Grid 12) := box11439_13_gram25_run0Rows.map Grid.ofRows
private theorem box11439_13_gram25_run0_eq : (box11439_13_gram23_right.bind (run row11439Orientation.signs 12 0x2130a276607232707083a7538753705393a853a887a385a3)) = box11439_13_gram25_run0 := by decide +kernel

private theorem box11439_13_gram25_run : box11439_13_gram23_right.bind (run row11439Orientation.signs 12 0x2130a276607232707083a7538753705393a853a887a385a3) = box11439_13_gram25_run0 :=
  box11439_13_gram25_run0_eq

private def box11439_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram25_run0 0 0 0 5 (92276533657368) false).map Grid.toRows)
private def box11439_13_gram25_left : Option (Grid 12) := box11439_13_gram25_leftRows.map Grid.ofRows
private theorem box11439_13_gram25_left_eq : splitChild? row11439Orientation.signs box11439_13_gram25_run0 0 0 0 5 (92276533657368) false = box11439_13_gram25_left := by decide +kernel

private def box11439_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram25_run0 0 0 0 5 (92276533657368) true).map Grid.toRows)
private def box11439_13_gram25_right : Option (Grid 12) := box11439_13_gram25_rightRows.map Grid.ofRows
private theorem box11439_13_gram25_right_eq : splitChild? row11439Orientation.signs box11439_13_gram25_run0 0 0 0 5 (92276533657368) true = box11439_13_gram25_right := by decide +kernel

private def box11439_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram25_left.bind (run row11439Orientation.signs 32 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a45183865342539143643276a1432121305320321063a585a342536452a15265326132432181502130532061205120321063a54253432142502130532032104051215051305120))).map Grid.toRows)
private def box11439_13_gram26_run0 : Option (Grid 12) := box11439_13_gram26_run0Rows.map Grid.ofRows
private theorem box11439_13_gram26_run0_eq : (box11439_13_gram25_left.bind (run row11439Orientation.signs 32 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a45183865342539143643276a1432121305320321063a585a342536452a15265326132432181502130532061205120321063a54253432142502130532032104051215051305120)) = box11439_13_gram26_run0 := by decide +kernel

private def box11439_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram26_run0.bind (run row11439Orientation.signs 22 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a4518386534253))).map Grid.toRows)
private def box11439_13_gram26_run32 : Option (Grid 12) := box11439_13_gram26_run32Rows.map Grid.ofRows
private theorem box11439_13_gram26_run32_eq : (box11439_13_gram26_run0.bind (run row11439Orientation.signs 22 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a4518386534253)) = box11439_13_gram26_run32 := by decide +kernel

private theorem box11439_13_gram26_run : box11439_13_gram25_left.bind (run row11439Orientation.signs 54 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a45183865342539143643276a1432121305320321063a585a342536452a15265326132432181502130532061205120321063a54253432142502130532032104051215051305120) = box11439_13_gram26_run32 :=
  run_from_eq row11439Orientation.signs 32 22 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a45183865342539143643276a1432121305320321063a585a342536452a15265326132432181502130532061205120321063a54253432142502130532032104051215051305120 box11439_13_gram26_run0_eq (box11439_13_gram26_run32_eq)

def box11439_13_gram26 : Tree 12 := .close 54 0x9385936485a364939653954393826432954192418231432121505320321092b682a6b27663a45183865342539143643276a1432121305320321063a585a342536452a15265326132432181502130532061205120321063a54253432142502130532032104051215051305120
private theorem box11439_13_gram26_checked : box11439_13_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram26_run (by decide +kernel)

private def box11439_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram25_right.bind (run row11439Orientation.signs 29 0x6172603276a163a1617276a1617276a1617276a161a3a183817021306120807370326032425032502130321063a5a05240314350215051306520))).map Grid.toRows)
private def box11439_13_gram27_run0 : Option (Grid 12) := box11439_13_gram27_run0Rows.map Grid.ofRows
private theorem box11439_13_gram27_run0_eq : (box11439_13_gram25_right.bind (run row11439Orientation.signs 29 0x6172603276a163a1617276a1617276a1617276a161a3a183817021306120807370326032425032502130321063a5a05240314350215051306520)) = box11439_13_gram27_run0 := by decide +kernel

private theorem box11439_13_gram27_run : box11439_13_gram25_right.bind (run row11439Orientation.signs 29 0x6172603276a163a1617276a1617276a1617276a161a3a183817021306120807370326032425032502130321063a5a05240314350215051306520) = box11439_13_gram27_run0 :=
  box11439_13_gram27_run0_eq

private def box11439_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram27_run0 0 0 3 5 (-50594021456306) false).map Grid.toRows)
private def box11439_13_gram27_left : Option (Grid 12) := box11439_13_gram27_leftRows.map Grid.ofRows
private theorem box11439_13_gram27_left_eq : splitChild? row11439Orientation.signs box11439_13_gram27_run0 0 0 3 5 (-50594021456306) false = box11439_13_gram27_left := by decide +kernel

private def box11439_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram27_run0 0 0 3 5 (-50594021456306) true).map Grid.toRows)
private def box11439_13_gram27_right : Option (Grid 12) := box11439_13_gram27_rightRows.map Grid.ofRows
private theorem box11439_13_gram27_right_eq : splitChild? row11439Orientation.signs box11439_13_gram27_run0 0 0 3 5 (-50594021456306) true = box11439_13_gram27_right := by decide +kernel

private def box11439_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram27_left.bind (run row11439Orientation.signs 32 0x82a6865365326132603263a4213032106432432121303210a27663a464322130321043216170425021505183603240a1213063a585a3a183a0734253705340536452653263a13250815051306520))).map Grid.toRows)
private def box11439_13_gram28_run0 : Option (Grid 12) := box11439_13_gram28_run0Rows.map Grid.ofRows
private theorem box11439_13_gram28_run0_eq : (box11439_13_gram27_left.bind (run row11439Orientation.signs 32 0x82a6865365326132603263a4213032106432432121303210a27663a464322130321043216170425021505183603240a1213063a585a3a183a0734253705340536452653263a13250815051306520)) = box11439_13_gram28_run0 := by decide +kernel

private def box11439_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram28_run0.bind (run row11439Orientation.signs 7 0x82a6865365326132603263a42130))).map Grid.toRows)
private def box11439_13_gram28_run32 : Option (Grid 12) := box11439_13_gram28_run32Rows.map Grid.ofRows
private theorem box11439_13_gram28_run32_eq : (box11439_13_gram28_run0.bind (run row11439Orientation.signs 7 0x82a6865365326132603263a42130)) = box11439_13_gram28_run32 := by decide +kernel

private theorem box11439_13_gram28_run : box11439_13_gram27_left.bind (run row11439Orientation.signs 39 0x82a6865365326132603263a4213032106432432121303210a27663a464322130321043216170425021505183603240a1213063a585a3a183a0734253705340536452653263a13250815051306520) = box11439_13_gram28_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0x82a6865365326132603263a4213032106432432121303210a27663a464322130321043216170425021505183603240a1213063a585a3a183a0734253705340536452653263a13250815051306520 box11439_13_gram28_run0_eq (box11439_13_gram28_run32_eq)

private def box11439_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram28_run32 0 0 3 10 (-174970418260590) false).map Grid.toRows)
private def box11439_13_gram28_left : Option (Grid 12) := box11439_13_gram28_leftRows.map Grid.ofRows
private theorem box11439_13_gram28_left_eq : splitChild? row11439Orientation.signs box11439_13_gram28_run32 0 0 3 10 (-174970418260590) false = box11439_13_gram28_left := by decide +kernel

private def box11439_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_13_gram28_run32 0 0 3 10 (-174970418260590) true).map Grid.toRows)
private def box11439_13_gram28_right : Option (Grid 12) := box11439_13_gram28_rightRows.map Grid.ofRows
private theorem box11439_13_gram28_right_eq : splitChild? row11439Orientation.signs box11439_13_gram28_run32 0 0 3 10 (-174970418260590) true = box11439_13_gram28_right := by decide +kernel

private def box11439_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram28_left.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram29_run0 : Option (Grid 12) := box11439_13_gram29_run0Rows.map Grid.ofRows
private theorem box11439_13_gram29_run0_eq : (box11439_13_gram28_left.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram29_run0 := by decide +kernel

private theorem box11439_13_gram29_run : box11439_13_gram28_left.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram29_run0 :=
  box11439_13_gram29_run0_eq

def box11439_13_gram29 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram29_checked : box11439_13_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box11439_13_gram29_run (by decide +kernel)

private def box11439_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram28_right.bind (run row11439Orientation.signs 32 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a08250425021507130a9b863a882a6ba76b87561a35183a0837083805381326132603276a163a140a186a093a863a8b5a787a385a361a3a183a083a75380528250))).map Grid.toRows)
private def box11439_13_gram30_run0 : Option (Grid 12) := box11439_13_gram30_run0Rows.map Grid.ofRows
private theorem box11439_13_gram30_run0_eq : (box11439_13_gram28_right.bind (run row11439Orientation.signs 32 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a08250425021507130a9b863a882a6ba76b87561a35183a0837083805381326132603276a163a140a186a093a863a8b5a787a385a361a3a183a083a75380528250)) = box11439_13_gram30_run0 := by decide +kernel

private def box11439_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram30_run0.bind (run row11439Orientation.signs 32 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a0))).map Grid.toRows)
private def box11439_13_gram30_run32 : Option (Grid 12) := box11439_13_gram30_run32Rows.map Grid.ofRows
private theorem box11439_13_gram30_run32_eq : (box11439_13_gram30_run0.bind (run row11439Orientation.signs 32 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a0)) = box11439_13_gram30_run32 := by decide +kernel

private def box11439_13_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram30_run32.bind (run row11439Orientation.signs 32 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a3))).map Grid.toRows)
private def box11439_13_gram30_run64 : Option (Grid 12) := box11439_13_gram30_run64Rows.map Grid.ofRows
private theorem box11439_13_gram30_run64_eq : (box11439_13_gram30_run32.bind (run row11439Orientation.signs 32 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a3)) = box11439_13_gram30_run64 := by decide +kernel

private def box11439_13_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram30_run64.bind (run row11439Orientation.signs 19 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130))).map Grid.toRows)
private def box11439_13_gram30_run96 : Option (Grid 12) := box11439_13_gram30_run96Rows.map Grid.ofRows
private theorem box11439_13_gram30_run96_eq : (box11439_13_gram30_run64.bind (run row11439Orientation.signs 19 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130)) = box11439_13_gram30_run96 := by decide +kernel

private theorem box11439_13_gram30_run : box11439_13_gram28_right.bind (run row11439Orientation.signs 115 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a08250425021507130a9b863a882a6ba76b87561a35183a0837083805381326132603276a163a140a186a093a863a8b5a787a385a361a3a183a083a75380528250) = box11439_13_gram30_run96 :=
  run_from_eq row11439Orientation.signs 32 83 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a08250425021507130a9b863a882a6ba76b87561a35183a0837083805381326132603276a163a140a186a093a863a8b5a787a385a361a3a183a083a75380528250 box11439_13_gram30_run0_eq (run_from_eq row11439Orientation.signs 32 51 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a0 box11439_13_gram30_run32_eq (run_from_eq row11439Orientation.signs 32 19 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a3 box11439_13_gram30_run64_eq (box11439_13_gram30_run96_eq)))

def box11439_13_gram30 : Tree 12 := .close 115 0x436242a121303210a475639464932183745393827432643263a1a76182314321425071302130321063a892b682a6b27672a561a3a18321837083b26396439243938250828132613276a163a140a1432186a082502130321063a892b682a6b376b27663a487a364a361a3a1832183a08392438052605264328132613263a1a7619241432186a065a02130321093a863a860a882a661a3a083914380526132603276a163a186a08250425021507130a9b863a882a6ba76b87561a35183a0837083805381326132603276a163a140a186a093a863a8b5a787a385a361a3a183a083a75380528250
private theorem box11439_13_gram30_checked : box11439_13_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram30_run (by decide +kernel)

def box11439_13_gram28 : Tree 12 := .split 39 0x82a6865365326132603263a4213032106432432121303210a27663a464322130321043216170425021505183603240a1213063a585a3a183a0734253705340536452653263a13250815051306520 3 10 (-174970418260590) box11439_13_gram29 box11439_13_gram30
private theorem box11439_13_gram28_checked : box11439_13_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box11439_13_gram28_run box11439_13_gram28_left_eq box11439_13_gram28_right_eq box11439_13_gram29_checked box11439_13_gram30_checked

private def box11439_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_13_gram27_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_13_gram31_run0 : Option (Grid 12) := box11439_13_gram31_run0Rows.map Grid.ofRows
private theorem box11439_13_gram31_run0_eq : (box11439_13_gram27_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_13_gram31_run0 := by decide +kernel

private theorem box11439_13_gram31_run : box11439_13_gram27_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_13_gram31_run0 :=
  box11439_13_gram31_run0_eq

def box11439_13_gram31 : Tree 12 := .close 2 0xa076a753
private theorem box11439_13_gram31_checked : box11439_13_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_13_gram31_run (by decide +kernel)

def box11439_13_gram27 : Tree 12 := .split 29 0x6172603276a163a1617276a1617276a1617276a161a3a183817021306120807370326032425032502130321063a5a05240314350215051306520 3 5 (-50594021456306) box11439_13_gram28 box11439_13_gram31
private theorem box11439_13_gram27_checked : box11439_13_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram27_run box11439_13_gram27_left_eq box11439_13_gram27_right_eq box11439_13_gram28_checked box11439_13_gram31_checked

def box11439_13_gram25 : Tree 12 := .split 12 0x2130a276607232707083a7538753705393a853a887a385a3 0 5 (92276533657368) box11439_13_gram26 box11439_13_gram27
private theorem box11439_13_gram25_checked : box11439_13_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram23_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram25_run box11439_13_gram25_left_eq box11439_13_gram25_right_eq box11439_13_gram26_checked box11439_13_gram27_checked

def box11439_13_gram23 : Tree 12 := .split 0 0x0 3 10 (-186300274118918) box11439_13_gram24 box11439_13_gram25
private theorem box11439_13_gram23_checked : box11439_13_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram23_run box11439_13_gram23_left_eq box11439_13_gram23_right_eq box11439_13_gram24_checked box11439_13_gram25_checked

def box11439_13_gram21 : Tree 12 := .split 0 0x0 0 5 (70745119805688) box11439_13_gram22 box11439_13_gram23
theorem box11439_13_gram21_checked : box11439_13_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box11439_13_gram21_run box11439_13_gram21_left_eq box11439_13_gram21_right_eq box11439_13_gram22_checked box11439_13_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
