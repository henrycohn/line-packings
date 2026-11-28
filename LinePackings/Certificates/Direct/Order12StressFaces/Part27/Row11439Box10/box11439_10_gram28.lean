module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box10.Bounds

/-! # Gram checks for row 11439 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_10_gram28_run : box11439_10_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram4_right

private def box11439_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram4_right 0 0 3 10 (-161990188302143) false).map Grid.toRows)
private def box11439_10_gram28_left : Option (Grid 12) := box11439_10_gram28_leftRows.map Grid.ofRows
private theorem box11439_10_gram28_left_eq : splitChild? row11439Orientation.signs box11439_10_gram4_right 0 0 3 10 (-161990188302143) false = box11439_10_gram28_left := by decide +kernel

private def box11439_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram4_right 0 0 3 10 (-161990188302143) true).map Grid.toRows)
private def box11439_10_gram28_right : Option (Grid 12) := box11439_10_gram28_rightRows.map Grid.ofRows
private theorem box11439_10_gram28_right_eq : splitChild? row11439Orientation.signs box11439_10_gram4_right 0 0 3 10 (-161990188302143) true = box11439_10_gram28_right := by decide +kernel

private theorem box11439_10_gram29_run : box11439_10_gram28_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram28_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram28_left

private def box11439_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram28_left 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram29_left : Option (Grid 12) := box11439_10_gram29_leftRows.map Grid.ofRows
private theorem box11439_10_gram29_left_eq : splitChild? row11439Orientation.signs box11439_10_gram28_left 0 0 0 5 (68964585593736) false = box11439_10_gram29_left := by decide +kernel

private def box11439_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram28_left 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram29_right : Option (Grid 12) := box11439_10_gram29_rightRows.map Grid.ofRows
private theorem box11439_10_gram29_right_eq : splitChild? row11439Orientation.signs box11439_10_gram28_left 0 0 0 5 (68964585593736) true = box11439_10_gram29_right := by decide +kernel

private def box11439_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram29_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_10_gram30_run0 : Option (Grid 12) := box11439_10_gram30_run0Rows.map Grid.ofRows
private theorem box11439_10_gram30_run0_eq : (box11439_10_gram29_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_10_gram30_run0 := by decide +kernel

private theorem box11439_10_gram30_run : box11439_10_gram29_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_10_gram30_run0 :=
  box11439_10_gram30_run0_eq

def box11439_10_gram30 : Tree 12 := .close 3 0x312021505130
private theorem box11439_10_gram30_checked : box11439_10_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram30_run (by decide +kernel)

private def box11439_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram29_right.bind (run row11439Orientation.signs 6 0x213032102130321021505130))).map Grid.toRows)
private def box11439_10_gram31_run0 : Option (Grid 12) := box11439_10_gram31_run0Rows.map Grid.ofRows
private theorem box11439_10_gram31_run0_eq : (box11439_10_gram29_right.bind (run row11439Orientation.signs 6 0x213032102130321021505130)) = box11439_10_gram31_run0 := by decide +kernel

private theorem box11439_10_gram31_run : box11439_10_gram29_right.bind (run row11439Orientation.signs 6 0x213032102130321021505130) = box11439_10_gram31_run0 :=
  box11439_10_gram31_run0_eq

private def box11439_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram31_run0 0 0 3 10 (-184920933208459) false).map Grid.toRows)
private def box11439_10_gram31_left : Option (Grid 12) := box11439_10_gram31_leftRows.map Grid.ofRows
private theorem box11439_10_gram31_left_eq : splitChild? row11439Orientation.signs box11439_10_gram31_run0 0 0 3 10 (-184920933208459) false = box11439_10_gram31_left := by decide +kernel

private def box11439_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram31_run0 0 0 3 10 (-184920933208459) true).map Grid.toRows)
private def box11439_10_gram31_right : Option (Grid 12) := box11439_10_gram31_rightRows.map Grid.ofRows
private theorem box11439_10_gram31_right_eq : splitChild? row11439Orientation.signs box11439_10_gram31_run0 0 0 3 10 (-184920933208459) true = box11439_10_gram31_right := by decide +kernel

private def box11439_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram31_left.bind (run row11439Orientation.signs 3 0xa076a75353a8))).map Grid.toRows)
private def box11439_10_gram32_run0 : Option (Grid 12) := box11439_10_gram32_run0Rows.map Grid.ofRows
private theorem box11439_10_gram32_run0_eq : (box11439_10_gram31_left.bind (run row11439Orientation.signs 3 0xa076a75353a8)) = box11439_10_gram32_run0 := by decide +kernel

private theorem box11439_10_gram32_run : box11439_10_gram31_left.bind (run row11439Orientation.signs 3 0xa076a75353a8) = box11439_10_gram32_run0 :=
  box11439_10_gram32_run0_eq

def box11439_10_gram32 : Tree 12 := .close 3 0xa076a75353a8
private theorem box11439_10_gram32_checked : box11439_10_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram32_run (by decide +kernel)

private def box11439_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram31_right.bind (run row11439Orientation.signs 12 0xa27676a582a585a387536072708393a853a887a385a3a753))).map Grid.toRows)
private def box11439_10_gram33_run0 : Option (Grid 12) := box11439_10_gram33_run0Rows.map Grid.ofRows
private theorem box11439_10_gram33_run0_eq : (box11439_10_gram31_right.bind (run row11439Orientation.signs 12 0xa27676a582a585a387536072708393a853a887a385a3a753)) = box11439_10_gram33_run0 := by decide +kernel

private theorem box11439_10_gram33_run : box11439_10_gram31_right.bind (run row11439Orientation.signs 12 0xa27676a582a585a387536072708393a853a887a385a3a753) = box11439_10_gram33_run0 :=
  box11439_10_gram33_run0_eq

private def box11439_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram33_run0 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11439_10_gram33_left : Option (Grid 12) := box11439_10_gram33_leftRows.map Grid.ofRows
private theorem box11439_10_gram33_left_eq : splitChild? row11439Orientation.signs box11439_10_gram33_run0 0 0 0 5 (91244018958479) false = box11439_10_gram33_left := by decide +kernel

private def box11439_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram33_run0 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11439_10_gram33_right : Option (Grid 12) := box11439_10_gram33_rightRows.map Grid.ofRows
private theorem box11439_10_gram33_right_eq : splitChild? row11439Orientation.signs box11439_10_gram33_run0 0 0 0 5 (91244018958479) true = box11439_10_gram33_right := by decide +kernel

private def box11439_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram33_left.bind (run row11439Orientation.signs 32 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753865342539143653276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120))).map Grid.toRows)
private def box11439_10_gram34_run0 : Option (Grid 12) := box11439_10_gram34_run0Rows.map Grid.ofRows
private theorem box11439_10_gram34_run0_eq : (box11439_10_gram33_left.bind (run row11439Orientation.signs 32 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753865342539143653276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120)) = box11439_10_gram34_run0 := by decide +kernel

private def box11439_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram34_run0.bind (run row11439Orientation.signs 23 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753))).map Grid.toRows)
private def box11439_10_gram34_run32 : Option (Grid 12) := box11439_10_gram34_run32Rows.map Grid.ofRows
private theorem box11439_10_gram34_run32_eq : (box11439_10_gram34_run0.bind (run row11439Orientation.signs 23 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753)) = box11439_10_gram34_run32 := by decide +kernel

private theorem box11439_10_gram34_run : box11439_10_gram33_left.bind (run row11439Orientation.signs 55 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753865342539143653276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120) = box11439_10_gram34_run32 :=
  run_from_eq row11439Orientation.signs 32 23 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753865342539143653276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120 box11439_10_gram34_run0_eq (box11439_10_gram34_run32_eq)

def box11439_10_gram34 : Tree 12 := .close 55 0x43966395938563a485a3965395439382637295326532643276a192418231432121305320321092b682a6b276a753865342539143653276a163a14321213064205320321085a3a183425381726172713276a14321425082302130532061203210a183617240518150215051305120
private theorem box11439_10_gram34_checked : box11439_10_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram34_run (by decide +kernel)

private def box11439_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram33_right.bind (run row11439Orientation.signs 12 0x2130612061a3a18381723250823021303210a05221505130))).map Grid.toRows)
private def box11439_10_gram35_run0 : Option (Grid 12) := box11439_10_gram35_run0Rows.map Grid.ofRows
private theorem box11439_10_gram35_run0_eq : (box11439_10_gram33_right.bind (run row11439Orientation.signs 12 0x2130612061a3a18381723250823021303210a05221505130)) = box11439_10_gram35_run0 := by decide +kernel

private theorem box11439_10_gram35_run : box11439_10_gram33_right.bind (run row11439Orientation.signs 12 0x2130612061a3a18381723250823021303210a05221505130) = box11439_10_gram35_run0 :=
  box11439_10_gram35_run0_eq

private def box11439_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram35_run0 0 0 3 5 (-48713801166544) false).map Grid.toRows)
private def box11439_10_gram35_left : Option (Grid 12) := box11439_10_gram35_leftRows.map Grid.ofRows
private theorem box11439_10_gram35_left_eq : splitChild? row11439Orientation.signs box11439_10_gram35_run0 0 0 3 5 (-48713801166544) false = box11439_10_gram35_left := by decide +kernel

private def box11439_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram35_run0 0 0 3 5 (-48713801166544) true).map Grid.toRows)
private def box11439_10_gram35_right : Option (Grid 12) := box11439_10_gram35_rightRows.map Grid.ofRows
private theorem box11439_10_gram35_right_eq : splitChild? row11439Orientation.signs box11439_10_gram35_run0 0 0 3 5 (-48713801166544) true = box11439_10_gram35_right := by decide +kernel

private def box11439_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram35_left.bind (run row11439Orientation.signs 32 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130))).map Grid.toRows)
private def box11439_10_gram36_run0 : Option (Grid 12) := box11439_10_gram36_run0Rows.map Grid.ofRows
private theorem box11439_10_gram36_run0_eq : (box11439_10_gram35_left.bind (run row11439Orientation.signs 32 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130)) = box11439_10_gram36_run0 := by decide +kernel

private def box11439_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram36_run0.bind (run row11439Orientation.signs 32 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a48653653264326032))).map Grid.toRows)
private def box11439_10_gram36_run32 : Option (Grid 12) := box11439_10_gram36_run32Rows.map Grid.ofRows
private theorem box11439_10_gram36_run32_eq : (box11439_10_gram36_run0.bind (run row11439Orientation.signs 32 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a48653653264326032)) = box11439_10_gram36_run32 := by decide +kernel

private def box11439_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram36_run32.bind (run row11439Orientation.signs 21 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a021303210))).map Grid.toRows)
private def box11439_10_gram36_run64 : Option (Grid 12) := box11439_10_gram36_run64Rows.map Grid.ofRows
private theorem box11439_10_gram36_run64_eq : (box11439_10_gram36_run32.bind (run row11439Orientation.signs 21 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a021303210)) = box11439_10_gram36_run64 := by decide +kernel

private theorem box11439_10_gram36_run : box11439_10_gram35_left.bind (run row11439Orientation.signs 85 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130) = box11439_10_gram36_run64 :=
  run_from_eq row11439Orientation.signs 32 53 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130 box11439_10_gram36_run0_eq (run_from_eq row11439Orientation.signs 32 21 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a48653653264326032 box11439_10_gram36_run32_eq (box11439_10_gram36_run64_eq))

def box11439_10_gram36 : Tree 12 := .close 85 0x802121808250813021308520321082a62183805286a0321082a62183a0838052605286a065a02130321060a882a62183a083865380526052653265a08520321063a860a882a663a4a0838653805265326432603265a02130321063a860a882a663a4865365326432603243212130321063a464536452653263a16571432182504250215051838053617276a140a1213085a361a3a183a073a753425370534053617276a1325081505130
private theorem box11439_10_gram36_checked : box11439_10_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram36_run (by decide +kernel)

private def box11439_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram35_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_10_gram37_run0 : Option (Grid 12) := box11439_10_gram37_run0Rows.map Grid.ofRows
private theorem box11439_10_gram37_run0_eq : (box11439_10_gram35_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_10_gram37_run0 := by decide +kernel

private theorem box11439_10_gram37_run : box11439_10_gram35_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_10_gram37_run0 :=
  box11439_10_gram37_run0_eq

def box11439_10_gram37 : Tree 12 := .close 2 0xa076a753
private theorem box11439_10_gram37_checked : box11439_10_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram37_run (by decide +kernel)

def box11439_10_gram35 : Tree 12 := .split 12 0x2130612061a3a18381723250823021303210a05221505130 3 5 (-48713801166544) box11439_10_gram36 box11439_10_gram37
private theorem box11439_10_gram35_checked : box11439_10_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram35_run box11439_10_gram35_left_eq box11439_10_gram35_right_eq box11439_10_gram36_checked box11439_10_gram37_checked

def box11439_10_gram33 : Tree 12 := .split 12 0xa27676a582a585a387536072708393a853a887a385a3a753 0 5 (91244018958479) box11439_10_gram34 box11439_10_gram35
private theorem box11439_10_gram33_checked : box11439_10_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram33_run box11439_10_gram33_left_eq box11439_10_gram33_right_eq box11439_10_gram34_checked box11439_10_gram35_checked

def box11439_10_gram31 : Tree 12 := .split 6 0x213032102130321021505130 3 10 (-184920933208459) box11439_10_gram32 box11439_10_gram33
private theorem box11439_10_gram31_checked : box11439_10_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram31_run box11439_10_gram31_left_eq box11439_10_gram31_right_eq box11439_10_gram32_checked box11439_10_gram33_checked

def box11439_10_gram29 : Tree 12 := .split 0 0x0 0 5 (68964585593736) box11439_10_gram30 box11439_10_gram31
private theorem box11439_10_gram29_checked : box11439_10_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram29_run box11439_10_gram29_left_eq box11439_10_gram29_right_eq box11439_10_gram30_checked box11439_10_gram31_checked

private def box11439_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram28_right.bind (run row11439Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box11439_10_gram38_run0 : Option (Grid 12) := box11439_10_gram38_run0Rows.map Grid.ofRows
private theorem box11439_10_gram38_run0_eq : (box11439_10_gram28_right.bind (run row11439Orientation.signs 1 0x87a3)) = box11439_10_gram38_run0 := by decide +kernel

private theorem box11439_10_gram38_run : box11439_10_gram28_right.bind (run row11439Orientation.signs 1 0x87a3) = box11439_10_gram38_run0 :=
  box11439_10_gram38_run0_eq

private def box11439_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram38_run0 0 0 0 5 (68964585593736) false).map Grid.toRows)
private def box11439_10_gram38_left : Option (Grid 12) := box11439_10_gram38_leftRows.map Grid.ofRows
private theorem box11439_10_gram38_left_eq : splitChild? row11439Orientation.signs box11439_10_gram38_run0 0 0 0 5 (68964585593736) false = box11439_10_gram38_left := by decide +kernel

private def box11439_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram38_run0 0 0 0 5 (68964585593736) true).map Grid.toRows)
private def box11439_10_gram38_right : Option (Grid 12) := box11439_10_gram38_rightRows.map Grid.ofRows
private theorem box11439_10_gram38_right_eq : splitChild? row11439Orientation.signs box11439_10_gram38_run0 0 0 0 5 (68964585593736) true = box11439_10_gram38_right := by decide +kernel

private def box11439_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram38_left.bind (run row11439Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11439_10_gram39_run0 : Option (Grid 12) := box11439_10_gram39_run0Rows.map Grid.ofRows
private theorem box11439_10_gram39_run0_eq : (box11439_10_gram38_left.bind (run row11439Orientation.signs 3 0x312021505130)) = box11439_10_gram39_run0 := by decide +kernel

private theorem box11439_10_gram39_run : box11439_10_gram38_left.bind (run row11439Orientation.signs 3 0x312021505130) = box11439_10_gram39_run0 :=
  box11439_10_gram39_run0_eq

def box11439_10_gram39 : Tree 12 := .close 3 0x312021505130
private theorem box11439_10_gram39_checked : box11439_10_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram39_run (by decide +kernel)

private def box11439_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram38_right.bind (run row11439Orientation.signs 4 0x2130321021505130))).map Grid.toRows)
private def box11439_10_gram40_run0 : Option (Grid 12) := box11439_10_gram40_run0Rows.map Grid.ofRows
private theorem box11439_10_gram40_run0_eq : (box11439_10_gram38_right.bind (run row11439Orientation.signs 4 0x2130321021505130)) = box11439_10_gram40_run0 := by decide +kernel

private theorem box11439_10_gram40_run : box11439_10_gram38_right.bind (run row11439Orientation.signs 4 0x2130321021505130) = box11439_10_gram40_run0 :=
  box11439_10_gram40_run0_eq

private def box11439_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram40_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
private def box11439_10_gram40_left : Option (Grid 12) := box11439_10_gram40_leftRows.map Grid.ofRows
private theorem box11439_10_gram40_left_eq : splitChild? row11439Orientation.signs box11439_10_gram40_run0 0 0 3 5 (-47336463770566) false = box11439_10_gram40_left := by decide +kernel

private def box11439_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram40_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
private def box11439_10_gram40_right : Option (Grid 12) := box11439_10_gram40_rightRows.map Grid.ofRows
private theorem box11439_10_gram40_right_eq : splitChild? row11439Orientation.signs box11439_10_gram40_run0 0 0 3 5 (-47336463770566) true = box11439_10_gram40_right := by decide +kernel

private def box11439_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram40_left.bind (run row11439Orientation.signs 2 0x42537053))).map Grid.toRows)
private def box11439_10_gram41_run0 : Option (Grid 12) := box11439_10_gram41_run0Rows.map Grid.ofRows
private theorem box11439_10_gram41_run0_eq : (box11439_10_gram40_left.bind (run row11439Orientation.signs 2 0x42537053)) = box11439_10_gram41_run0 := by decide +kernel

private theorem box11439_10_gram41_run : box11439_10_gram40_left.bind (run row11439Orientation.signs 2 0x42537053) = box11439_10_gram41_run0 :=
  box11439_10_gram41_run0_eq

private def box11439_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram41_run0 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box11439_10_gram41_left : Option (Grid 12) := box11439_10_gram41_leftRows.map Grid.ofRows
private theorem box11439_10_gram41_left_eq : splitChild? row11439Orientation.signs box11439_10_gram41_run0 0 0 3 10 (-139059443395828) false = box11439_10_gram41_left := by decide +kernel

private def box11439_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram41_run0 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box11439_10_gram41_right : Option (Grid 12) := box11439_10_gram41_rightRows.map Grid.ofRows
private theorem box11439_10_gram41_right_eq : splitChild? row11439Orientation.signs box11439_10_gram41_run0 0 0 3 10 (-139059443395828) true = box11439_10_gram41_right := by decide +kernel

private def box11439_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram41_left.bind (run row11439Orientation.signs 32 0x6452653240a14210321063a5518365a221303210a183a253817240a121502130321051838172a052215021303210a183518381722150823021303210518381502150213032105183a07381707083875393a8a27676a582a585a3a753))).map Grid.toRows)
private def box11439_10_gram42_run0 : Option (Grid 12) := box11439_10_gram42_run0Rows.map Grid.ofRows
private theorem box11439_10_gram42_run0_eq : (box11439_10_gram41_left.bind (run row11439Orientation.signs 32 0x6452653240a14210321063a5518365a221303210a183a253817240a121502130321051838172a052215021303210a183518381722150823021303210518381502150213032105183a07381707083875393a8a27676a582a585a3a753)) = box11439_10_gram42_run0 := by decide +kernel

private def box11439_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram42_run0.bind (run row11439Orientation.signs 14 0x6452653240a14210321063a5518365a221303210a183a253817240a1))).map Grid.toRows)
private def box11439_10_gram42_run32 : Option (Grid 12) := box11439_10_gram42_run32Rows.map Grid.ofRows
private theorem box11439_10_gram42_run32_eq : (box11439_10_gram42_run0.bind (run row11439Orientation.signs 14 0x6452653240a14210321063a5518365a221303210a183a253817240a1)) = box11439_10_gram42_run32 := by decide +kernel

private theorem box11439_10_gram42_run : box11439_10_gram41_left.bind (run row11439Orientation.signs 46 0x6452653240a14210321063a5518365a221303210a183a253817240a121502130321051838172a052215021303210a183518381722150823021303210518381502150213032105183a07381707083875393a8a27676a582a585a3a753) = box11439_10_gram42_run32 :=
  run_from_eq row11439Orientation.signs 32 14 0x6452653240a14210321063a5518365a221303210a183a253817240a121502130321051838172a052215021303210a183518381722150823021303210518381502150213032105183a07381707083875393a8a27676a582a585a3a753 box11439_10_gram42_run0_eq (box11439_10_gram42_run32_eq)

private def box11439_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram42_run32 0 0 0 5 (91244018958479) false).map Grid.toRows)
private def box11439_10_gram42_left : Option (Grid 12) := box11439_10_gram42_leftRows.map Grid.ofRows
private theorem box11439_10_gram42_left_eq : splitChild? row11439Orientation.signs box11439_10_gram42_run32 0 0 0 5 (91244018958479) false = box11439_10_gram42_left := by decide +kernel

private def box11439_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram42_run32 0 0 0 5 (91244018958479) true).map Grid.toRows)
private def box11439_10_gram42_right : Option (Grid 12) := box11439_10_gram42_rightRows.map Grid.ofRows
private theorem box11439_10_gram42_right_eq : splitChild? row11439Orientation.signs box11439_10_gram42_run32 0 0 0 5 (91244018958479) true = box11439_10_gram42_right := by decide +kernel

private def box11439_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram42_left.bind (run row11439Orientation.signs 15 0x52a1a150213051203210a253a04343214021213053203210a05221505130))).map Grid.toRows)
private def box11439_10_gram43_run0 : Option (Grid 12) := box11439_10_gram43_run0Rows.map Grid.ofRows
private theorem box11439_10_gram43_run0_eq : (box11439_10_gram42_left.bind (run row11439Orientation.signs 15 0x52a1a150213051203210a253a04343214021213053203210a05221505130)) = box11439_10_gram43_run0 := by decide +kernel

private theorem box11439_10_gram43_run : box11439_10_gram42_left.bind (run row11439Orientation.signs 15 0x52a1a150213051203210a253a04343214021213053203210a05221505130) = box11439_10_gram43_run0 :=
  box11439_10_gram43_run0_eq

def box11439_10_gram43 : Tree 12 := .close 15 0x52a1a150213051203210a253a04343214021213053203210a05221505130
private theorem box11439_10_gram43_checked : box11439_10_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram43_run (by decide +kernel)

private def box11439_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram42_right.bind (run row11439Orientation.signs 32 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a082504250615021502130321060a882a68653a253805391436532603240a1432185a051a0a1502130321063a4a05380534053a043a052643243214250325021502130))).map Grid.toRows)
private def box11439_10_gram44_run0 : Option (Grid 12) := box11439_10_gram44_run0Rows.map Grid.ofRows
private theorem box11439_10_gram44_run0_eq : (box11439_10_gram42_right.bind (run row11439Orientation.signs 32 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a082504250615021502130321060a882a68653a253805391436532603240a1432185a051a0a1502130321063a4a05380534053a043a052643243214250325021502130)) = box11439_10_gram44_run0 := by decide +kernel

private def box11439_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram44_run0.bind (run row11439Orientation.signs 32 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a08250))).map Grid.toRows)
private def box11439_10_gram44_run32 : Option (Grid 12) := box11439_10_gram44_run32Rows.map Grid.ofRows
private theorem box11439_10_gram44_run32_eq : (box11439_10_gram44_run0.bind (run row11439Orientation.signs 32 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a08250)) = box11439_10_gram44_run32 := by decide +kernel

private def box11439_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram44_run32.bind (run row11439Orientation.signs 7 0x3296639596859385928592639653))).map Grid.toRows)
private def box11439_10_gram44_run64 : Option (Grid 12) := box11439_10_gram44_run64Rows.map Grid.ofRows
private theorem box11439_10_gram44_run64_eq : (box11439_10_gram44_run32.bind (run row11439Orientation.signs 7 0x3296639596859385928592639653)) = box11439_10_gram44_run64 := by decide +kernel

private theorem box11439_10_gram44_run : box11439_10_gram42_right.bind (run row11439Orientation.signs 71 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a082504250615021502130321060a882a68653a253805391436532603240a1432185a051a0a1502130321063a4a05380534053a043a052643243214250325021502130) = box11439_10_gram44_run64 :=
  run_from_eq row11439Orientation.signs 32 39 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a082504250615021502130321060a882a68653a253805391436532603240a1432185a051a0a1502130321063a4a05380534053a043a052643243214250325021502130 box11439_10_gram44_run0_eq (run_from_eq row11439Orientation.signs 32 7 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a08250 box11439_10_gram44_run32_eq (box11439_10_gram44_run64_eq))

def box11439_10_gram44 : Tree 12 := .close 71 0x3296639596859385928592639653954395829382432186a08250213085206520321063a860a892b682a6b2769243605276a1432186a065a02130321060a88053865261526052924185a065a082504250615021502130321060a882a68653a253805391436532603240a1432185a051a0a1502130321063a4a05380534053a043a052643243214250325021502130
private theorem box11439_10_gram44_checked : box11439_10_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram44_run (by decide +kernel)

def box11439_10_gram42 : Tree 12 := .split 46 0x6452653240a14210321063a5518365a221303210a183a253817240a121502130321051838172a052215021303210a183518381722150823021303210518381502150213032105183a07381707083875393a8a27676a582a585a3a753 0 5 (91244018958479) box11439_10_gram43 box11439_10_gram44
private theorem box11439_10_gram42_checked : box11439_10_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram41_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram42_run box11439_10_gram42_left_eq box11439_10_gram42_right_eq box11439_10_gram43_checked box11439_10_gram44_checked

private def box11439_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram41_right.bind (run row11439Orientation.signs 32 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5a18351838172a052a2712150823021303210a183518381722150823021303210518381728230213032102150a2765183a073817076a87083875382a585a3a753))).map Grid.toRows)
private def box11439_10_gram45_run0 : Option (Grid 12) := box11439_10_gram45_run0Rows.map Grid.ofRows
private theorem box11439_10_gram45_run0_eq : (box11439_10_gram41_right.bind (run row11439Orientation.signs 32 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5a18351838172a052a2712150823021303210a183518381722150823021303210518381728230213032102150a2765183a073817076a87083875382a585a3a753)) = box11439_10_gram45_run0 := by decide +kernel

private def box11439_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram45_run0.bind (run row11439Orientation.signs 23 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5))).map Grid.toRows)
private def box11439_10_gram45_run32 : Option (Grid 12) := box11439_10_gram45_run32Rows.map Grid.ofRows
private theorem box11439_10_gram45_run32_eq : (box11439_10_gram45_run0.bind (run row11439Orientation.signs 23 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5)) = box11439_10_gram45_run32 := by decide +kernel

private theorem box11439_10_gram45_run : box11439_10_gram41_right.bind (run row11439Orientation.signs 55 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5a18351838172a052a2712150823021303210a183518381722150823021303210518381728230213032102150a2765183a073817076a87083875382a585a3a753) = box11439_10_gram45_run32 :=
  run_from_eq row11439Orientation.signs 32 23 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5a18351838172a052a2712150823021303210a183518381722150823021303210518381728230213032102150a2765183a073817076a87083875382a585a3a753 box11439_10_gram45_run0_eq (box11439_10_gram45_run32_eq)

def box11439_10_gram45 : Tree 12 := .close 55 0xa421a1502150a130213051204210321032a55183a073a2538172a152a0525132703240a1a27121502130321032a5a18351838172a052a2712150823021303210a183518381722150823021303210518381728230213032102150a2765183a073817076a87083875382a585a3a753
private theorem box11439_10_gram45_checked : box11439_10_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram45_run (by decide +kernel)

def box11439_10_gram41 : Tree 12 := .split 2 0x42537053 3 10 (-139059443395828) box11439_10_gram42 box11439_10_gram45
private theorem box11439_10_gram41_checked : box11439_10_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box11439_10_gram41_run box11439_10_gram41_left_eq box11439_10_gram41_right_eq box11439_10_gram42_checked box11439_10_gram45_checked

private def box11439_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram40_right.bind (run row11439Orientation.signs 32 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b0726532643243214253405343212130321064a563a5637542536532432121304320321042514051512065a2a152a052213051203210a25321303210a27676a563a585a3a753875321505130))).map Grid.toRows)
private def box11439_10_gram46_run0 : Option (Grid 12) := box11439_10_gram46_run0Rows.map Grid.ofRows
private theorem box11439_10_gram46_run0_eq : (box11439_10_gram40_right.bind (run row11439Orientation.signs 32 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b0726532643243214253405343212130321064a563a5637542536532432121304320321042514051512065a2a152a052213051203210a25321303210a27676a563a585a3a753875321505130)) = box11439_10_gram46_run0 := by decide +kernel

private def box11439_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram46_run0.bind (run row11439Orientation.signs 32 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b07265326432432142534053))).map Grid.toRows)
private def box11439_10_gram46_run32 : Option (Grid 12) := box11439_10_gram46_run32Rows.map Grid.ofRows
private theorem box11439_10_gram46_run32_eq : (box11439_10_gram46_run0.bind (run row11439Orientation.signs 32 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b07265326432432142534053)) = box11439_10_gram46_run32 := by decide +kernel

private def box11439_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram46_run32.bind (run row11439Orientation.signs 17 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a13210))).map Grid.toRows)
private def box11439_10_gram46_run64 : Option (Grid 12) := box11439_10_gram46_run64Rows.map Grid.ofRows
private theorem box11439_10_gram46_run64_eq : (box11439_10_gram46_run32.bind (run row11439Orientation.signs 17 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a13210)) = box11439_10_gram46_run64 := by decide +kernel

private theorem box11439_10_gram46_run : box11439_10_gram40_right.bind (run row11439Orientation.signs 81 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b0726532643243214253405343212130321064a563a5637542536532432121304320321042514051512065a2a152a052213051203210a25321303210a27676a563a585a3a753875321505130) = box11439_10_gram46_run64 :=
  run_from_eq row11439Orientation.signs 32 49 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b0726532643243214253405343212130321064a563a5637542536532432121304320321042514051512065a2a152a052213051203210a25321303210a27676a563a585a3a753875321505130 box11439_10_gram46_run0_eq (run_from_eq row11439Orientation.signs 32 17 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b07265326432432142534053 box11439_10_gram46_run32_eq (box11439_10_gram46_run64_eq))

private def box11439_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram46_run64 0 0 3 10 (-139059443395828) false).map Grid.toRows)
private def box11439_10_gram46_left : Option (Grid 12) := box11439_10_gram46_leftRows.map Grid.ofRows
private theorem box11439_10_gram46_left_eq : splitChild? row11439Orientation.signs box11439_10_gram46_run64 0 0 3 10 (-139059443395828) false = box11439_10_gram46_left := by decide +kernel

private def box11439_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram46_run64 0 0 3 10 (-139059443395828) true).map Grid.toRows)
private def box11439_10_gram46_right : Option (Grid 12) := box11439_10_gram46_rightRows.map Grid.ofRows
private theorem box11439_10_gram46_right_eq : splitChild? row11439Orientation.signs box11439_10_gram46_run64 0 0 3 10 (-139059443395828) true = box11439_10_gram46_right := by decide +kernel

private def box11439_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram46_left.bind (run row11439Orientation.signs 32 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b57386538253425381726172653276a14321b8a0b3a863a8b0a8b5a7b3a761a782a6ba76a27676a563a5b87587a385a3a183a7538653425381726172653276a14321))).map Grid.toRows)
private def box11439_10_gram47_run0 : Option (Grid 12) := box11439_10_gram47_run0Rows.map Grid.ofRows
private theorem box11439_10_gram47_run0_eq : (box11439_10_gram46_left.bind (run row11439Orientation.signs 32 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b57386538253425381726172653276a14321b8a0b3a863a8b0a8b5a7b3a761a782a6ba76a27676a563a5b87587a385a3a183a7538653425381726172653276a14321)) = box11439_10_gram47_run0 := by decide +kernel

private def box11439_10_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram47_run0.bind (run row11439Orientation.signs 32 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b573))).map Grid.toRows)
private def box11439_10_gram47_run32 : Option (Grid 12) := box11439_10_gram47_run32Rows.map Grid.ofRows
private theorem box11439_10_gram47_run32_eq : (box11439_10_gram47_run0.bind (run row11439Orientation.signs 32 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b573)) = box11439_10_gram47_run32 := by decide +kernel

private def box11439_10_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram47_run32.bind (run row11439Orientation.signs 32 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7))).map Grid.toRows)
private def box11439_10_gram47_run64 : Option (Grid 12) := box11439_10_gram47_run64Rows.map Grid.ofRows
private theorem box11439_10_gram47_run64_eq : (box11439_10_gram47_run32.bind (run row11439Orientation.signs 32 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7)) = box11439_10_gram47_run64 := by decide +kernel

private def box11439_10_gram47_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram47_run64.bind (run row11439Orientation.signs 4 0x9382934292418231))).map Grid.toRows)
private def box11439_10_gram47_run96 : Option (Grid 12) := box11439_10_gram47_run96Rows.map Grid.ofRows
private theorem box11439_10_gram47_run96_eq : (box11439_10_gram47_run64.bind (run row11439Orientation.signs 4 0x9382934292418231)) = box11439_10_gram47_run96 := by decide +kernel

private theorem box11439_10_gram47_run : box11439_10_gram46_left.bind (run row11439Orientation.signs 100 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b57386538253425381726172653276a14321b8a0b3a863a8b0a8b5a7b3a761a782a6ba76a27676a563a5b87587a385a3a183a7538653425381726172653276a14321) = box11439_10_gram47_run96 :=
  run_from_eq row11439Orientation.signs 32 68 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b57386538253425381726172653276a14321b8a0b3a863a8b0a8b5a7b3a761a782a6ba76a27676a563a5b87587a385a3a183a7538653425381726172653276a14321 box11439_10_gram47_run0_eq (run_from_eq row11439Orientation.signs 32 36 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b573 box11439_10_gram47_run32_eq (run_from_eq row11439Orientation.signs 32 4 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7 box11439_10_gram47_run64_eq (box11439_10_gram47_run96_eq)))

def box11439_10_gram47 : Tree 12 := .close 100 0x938293429241823143212130321091ba21baa9b8b1a792b682a6ba76b276a176b8538653a25372534253b1a26172653276a1b2a14321b8a0b1a02130321096baa9b863a8b0a8b1a7b187ba76b276a17663a5b37565a361a37183b573b8538653425361726532813276a14321b8a02150b3a863a861a782a6ba7663a5b875b375915471835183b57386538253425381726172653276a14321b8a0b3a863a8b0a8b5a7b3a761a782a6ba76a27676a563a5b87587a385a3a183a7538653425381726172653276a14321
private theorem box11439_10_gram47_checked : box11439_10_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box11439_10_gram47_run (by decide +kernel)

private def box11439_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_gram46_right.bind (run row11439Orientation.signs 2 0x312032a5))).map Grid.toRows)
private def box11439_10_gram48_run0 : Option (Grid 12) := box11439_10_gram48_run0Rows.map Grid.ofRows
private theorem box11439_10_gram48_run0_eq : (box11439_10_gram46_right.bind (run row11439Orientation.signs 2 0x312032a5)) = box11439_10_gram48_run0 := by decide +kernel

private theorem box11439_10_gram48_run : box11439_10_gram46_right.bind (run row11439Orientation.signs 2 0x312032a5) = box11439_10_gram48_run0 :=
  box11439_10_gram48_run0_eq

def box11439_10_gram48 : Tree 12 := .close 2 0x312032a5
private theorem box11439_10_gram48_checked : box11439_10_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram46_right = true :=
  Tree.checkToFrom_close_eq box11439_10_gram48_run (by decide +kernel)

def box11439_10_gram46 : Tree 12 := .split 81 0x63a882a686536172653276a163a863a4a183865381726172a1426532643276a1321063a882a663a4a1838653a253725342538172617265326432432185a021306120321060a882a6637563a4865372534253a053a043b0726532643243214253405343212130321064a563a5637542536532432121304320321042514051512065a2a152a052213051203210a25321303210a27676a563a585a3a753875321505130 3 10 (-139059443395828) box11439_10_gram47 box11439_10_gram48
private theorem box11439_10_gram46_checked : box11439_10_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram46_run box11439_10_gram46_left_eq box11439_10_gram46_right_eq box11439_10_gram47_checked box11439_10_gram48_checked

def box11439_10_gram40 : Tree 12 := .split 4 0x2130321021505130 3 5 (-47336463770566) box11439_10_gram41 box11439_10_gram46
private theorem box11439_10_gram40_checked : box11439_10_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram40_run box11439_10_gram40_left_eq box11439_10_gram40_right_eq box11439_10_gram41_checked box11439_10_gram46_checked

def box11439_10_gram38 : Tree 12 := .split 1 0x87a3 0 5 (68964585593736) box11439_10_gram39 box11439_10_gram40
private theorem box11439_10_gram38_checked : box11439_10_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram38_run box11439_10_gram38_left_eq box11439_10_gram38_right_eq box11439_10_gram39_checked box11439_10_gram40_checked

def box11439_10_gram28 : Tree 12 := .split 0 0x0 3 10 (-161990188302143) box11439_10_gram29 box11439_10_gram38
theorem box11439_10_gram28_checked : box11439_10_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_10_gram28_run box11439_10_gram28_left_eq box11439_10_gram28_right_eq box11439_10_gram29_checked box11439_10_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
