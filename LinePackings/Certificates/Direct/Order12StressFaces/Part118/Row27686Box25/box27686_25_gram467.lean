module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram459_right.bind (run row27686Orientation.signs 4 0x43a787a3a471a371))).map Grid.toRows)
private def box27686_25_gram467_run0 : Option (Grid 12) := box27686_25_gram467_run0Rows.map Grid.ofRows
private theorem box27686_25_gram467_run0_eq : (box27686_25_gram459_right.bind (run row27686Orientation.signs 4 0x43a787a3a471a371)) = box27686_25_gram467_run0 := by decide +kernel

private theorem box27686_25_gram467_run : box27686_25_gram459_right.bind (run row27686Orientation.signs 4 0x43a787a3a471a371) = box27686_25_gram467_run0 :=
  box27686_25_gram467_run0_eq

private def box27686_25_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram467_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram467_left : Option (Grid 12) := box27686_25_gram467_leftRows.map Grid.ofRows
private theorem box27686_25_gram467_left_eq : splitChild? row27686Orientation.signs box27686_25_gram467_run0 0 0 3 7 (7877775931097) false = box27686_25_gram467_left := by decide +kernel

private def box27686_25_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram467_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram467_right : Option (Grid 12) := box27686_25_gram467_rightRows.map Grid.ofRows
private theorem box27686_25_gram467_right_eq : splitChild? row27686Orientation.signs box27686_25_gram467_run0 0 0 3 7 (7877775931097) true = box27686_25_gram467_right := by decide +kernel

private def box27686_25_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram467_left.bind (run row27686Orientation.signs 19 0x2173213032102173974021303210217363727032213032102173403121303210217343717031))).map Grid.toRows)
private def box27686_25_gram468_run0 : Option (Grid 12) := box27686_25_gram468_run0Rows.map Grid.ofRows
private theorem box27686_25_gram468_run0_eq : (box27686_25_gram467_left.bind (run row27686Orientation.signs 19 0x2173213032102173974021303210217363727032213032102173403121303210217343717031)) = box27686_25_gram468_run0 := by decide +kernel

private theorem box27686_25_gram468_run : box27686_25_gram467_left.bind (run row27686Orientation.signs 19 0x2173213032102173974021303210217363727032213032102173403121303210217343717031) = box27686_25_gram468_run0 :=
  box27686_25_gram468_run0_eq

private def box27686_25_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram468_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram468_left : Option (Grid 12) := box27686_25_gram468_leftRows.map Grid.ofRows
private theorem box27686_25_gram468_left_eq : splitChild? row27686Orientation.signs box27686_25_gram468_run0 0 0 1 10 (106521794291261) false = box27686_25_gram468_left := by decide +kernel

private def box27686_25_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram468_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram468_right : Option (Grid 12) := box27686_25_gram468_rightRows.map Grid.ofRows
private theorem box27686_25_gram468_right_eq : splitChild? row27686Orientation.signs box27686_25_gram468_run0 0 0 1 10 (106521794291261) true = box27686_25_gram468_right := by decide +kernel

private def box27686_25_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram468_left.bind (run row27686Orientation.signs 32 0x96b891749783817387a1847197318621984082738173807387a18471817387a19174849397838173763287a198408173807376536352615287a184a184735273817387a15371213032108173217387a175a1a47121303210))).map Grid.toRows)
private def box27686_25_gram469_run0 : Option (Grid 12) := box27686_25_gram469_run0Rows.map Grid.ofRows
private theorem box27686_25_gram469_run0_eq : (box27686_25_gram468_left.bind (run row27686Orientation.signs 32 0x96b891749783817387a1847197318621984082738173807387a18471817387a19174849397838173763287a198408173807376536352615287a184a184735273817387a15371213032108173217387a175a1a47121303210)) = box27686_25_gram469_run0 := by decide +kernel

private def box27686_25_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram469_run0.bind (run row27686Orientation.signs 12 0x96b891749783817387a18471973186219840827381738073))).map Grid.toRows)
private def box27686_25_gram469_run32 : Option (Grid 12) := box27686_25_gram469_run32Rows.map Grid.ofRows
private theorem box27686_25_gram469_run32_eq : (box27686_25_gram469_run0.bind (run row27686Orientation.signs 12 0x96b891749783817387a18471973186219840827381738073)) = box27686_25_gram469_run32 := by decide +kernel

private theorem box27686_25_gram469_run : box27686_25_gram468_left.bind (run row27686Orientation.signs 44 0x96b891749783817387a1847197318621984082738173807387a18471817387a19174849397838173763287a198408173807376536352615287a184a184735273817387a15371213032108173217387a175a1a47121303210) = box27686_25_gram469_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x96b891749783817387a1847197318621984082738173807387a18471817387a19174849397838173763287a198408173807376536352615287a184a184735273817387a15371213032108173217387a175a1a47121303210 box27686_25_gram469_run0_eq (box27686_25_gram469_run32_eq)

private def box27686_25_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram469_run32 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram469_left : Option (Grid 12) := box27686_25_gram469_leftRows.map Grid.ofRows
private theorem box27686_25_gram469_left_eq : splitChild? row27686Orientation.signs box27686_25_gram469_run32 0 0 1 7 (-61157902896872) false = box27686_25_gram469_left := by decide +kernel

private def box27686_25_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram469_run32 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram469_right : Option (Grid 12) := box27686_25_gram469_rightRows.map Grid.ofRows
private theorem box27686_25_gram469_right_eq : splitChild? row27686Orientation.signs box27686_25_gram469_run32 0 0 1 7 (-61157902896872) true = box27686_25_gram469_right := by decide +kernel

private def box27686_25_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram469_left.bind (run row27686Orientation.signs 32 0x9673765396436472637264a1a69176919671637197314231762161a996b861a5a685a9749174a983978385739173a65376539843635287a185a175a1a4718471a37153714371))).map Grid.toRows)
private def box27686_25_gram470_run0 : Option (Grid 12) := box27686_25_gram470_run0Rows.map Grid.ofRows
private theorem box27686_25_gram470_run0_eq : (box27686_25_gram469_left.bind (run row27686Orientation.signs 32 0x9673765396436472637264a1a69176919671637197314231762161a996b861a5a685a9749174a983978385739173a65376539843635287a185a175a1a4718471a37153714371)) = box27686_25_gram470_run0 := by decide +kernel

private def box27686_25_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram470_run0.bind (run row27686Orientation.signs 3 0x967376539643))).map Grid.toRows)
private def box27686_25_gram470_run32 : Option (Grid 12) := box27686_25_gram470_run32Rows.map Grid.ofRows
private theorem box27686_25_gram470_run32_eq : (box27686_25_gram470_run0.bind (run row27686Orientation.signs 3 0x967376539643)) = box27686_25_gram470_run32 := by decide +kernel

private theorem box27686_25_gram470_run : box27686_25_gram469_left.bind (run row27686Orientation.signs 35 0x9673765396436472637264a1a69176919671637197314231762161a996b861a5a685a9749174a983978385739173a65376539843635287a185a175a1a4718471a37153714371) = box27686_25_gram470_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x9673765396436472637264a1a69176919671637197314231762161a996b861a5a685a9749174a983978385739173a65376539843635287a185a175a1a4718471a37153714371 box27686_25_gram470_run0_eq (box27686_25_gram470_run32_eq)

def box27686_25_gram470 : Tree 12 := .close 35 0x9673765396436472637264a1a69176919671637197314231762161a996b861a5a685a9749174a983978385739173a65376539843635287a185a175a1a4718471a37153714371
private theorem box27686_25_gram470_checked : box27686_25_gram470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram469_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram470_run (by decide +kernel)

private def box27686_25_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram469_right.bind (run row27686Orientation.signs 31 0x8162615282612130321086b961a996b898b661a5a685a974a98385738273527381732173a653635287a185a175a19671a471a37153719731862176219840))).map Grid.toRows)
private def box27686_25_gram471_run0 : Option (Grid 12) := box27686_25_gram471_run0Rows.map Grid.ofRows
private theorem box27686_25_gram471_run0_eq : (box27686_25_gram469_right.bind (run row27686Orientation.signs 31 0x8162615282612130321086b961a996b898b661a5a685a974a98385738273527381732173a653635287a185a175a19671a471a37153719731862176219840)) = box27686_25_gram471_run0 := by decide +kernel

private theorem box27686_25_gram471_run : box27686_25_gram469_right.bind (run row27686Orientation.signs 31 0x8162615282612130321086b961a996b898b661a5a685a974a98385738273527381732173a653635287a185a175a19671a471a37153719731862176219840) = box27686_25_gram471_run0 :=
  box27686_25_gram471_run0_eq

def box27686_25_gram471 : Tree 12 := .close 31 0x8162615282612130321086b961a996b898b661a5a685a974a98385738273527381732173a653635287a185a175a19671a471a37153719731862176219840
private theorem box27686_25_gram471_checked : box27686_25_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram469_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram471_run (by decide +kernel)

def box27686_25_gram469 : Tree 12 := .split 44 0x96b891749783817387a1847197318621984082738173807387a18471817387a19174849397838173763287a198408173807376536352615287a184a184735273817387a15371213032108173217387a175a1a47121303210 1 7 (-61157902896872) box27686_25_gram470 box27686_25_gram471
private theorem box27686_25_gram469_checked : box27686_25_gram469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram468_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram469_run box27686_25_gram469_left_eq box27686_25_gram469_right_eq box27686_25_gram470_checked box27686_25_gram471_checked

private def box27686_25_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram468_right.bind (run row27686Orientation.signs 12 0x857352737653537121303210957487a175a154a121303210))).map Grid.toRows)
private def box27686_25_gram472_run0 : Option (Grid 12) := box27686_25_gram472_run0Rows.map Grid.ofRows
private theorem box27686_25_gram472_run0_eq : (box27686_25_gram468_right.bind (run row27686Orientation.signs 12 0x857352737653537121303210957487a175a154a121303210)) = box27686_25_gram472_run0 := by decide +kernel

private theorem box27686_25_gram472_run : box27686_25_gram468_right.bind (run row27686Orientation.signs 12 0x857352737653537121303210957487a175a154a121303210) = box27686_25_gram472_run0 :=
  box27686_25_gram472_run0_eq

private def box27686_25_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram472_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram472_left : Option (Grid 12) := box27686_25_gram472_leftRows.map Grid.ofRows
private theorem box27686_25_gram472_left_eq : splitChild? row27686Orientation.signs box27686_25_gram472_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram472_left := by decide +kernel

private def box27686_25_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram472_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram472_right : Option (Grid 12) := box27686_25_gram472_rightRows.map Grid.ofRows
private theorem box27686_25_gram472_right_eq : splitChild? row27686Orientation.signs box27686_25_gram472_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram472_right := by decide +kernel

private def box27686_25_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram472_left.bind (run row27686Orientation.signs 32 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a184715471537197314031a940984084a787a382a380a38493a273827352738173a0738073a9539853765395439143635287a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram473_run0 : Option (Grid 12) := box27686_25_gram473_run0Rows.map Grid.ofRows
private theorem box27686_25_gram473_run0_eq : (box27686_25_gram472_left.bind (run row27686Orientation.signs 32 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a184715471537197314031a940984084a787a382a380a38493a273827352738173a0738073a9539853765395439143635287a175a154a1a471a371537143717031)) = box27686_25_gram473_run0 := by decide +kernel

private def box27686_25_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram473_run0.bind (run row27686Orientation.signs 32 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a1))).map Grid.toRows)
private def box27686_25_gram473_run32 : Option (Grid 12) := box27686_25_gram473_run32Rows.map Grid.ofRows
private theorem box27686_25_gram473_run32_eq : (box27686_25_gram473_run0.bind (run row27686Orientation.signs 32 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a1)) = box27686_25_gram473_run32 := by decide +kernel

private def box27686_25_gram473_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram473_run32.bind (run row27686Orientation.signs 17 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b8))).map Grid.toRows)
private def box27686_25_gram473_run64 : Option (Grid 12) := box27686_25_gram473_run64Rows.map Grid.ofRows
private theorem box27686_25_gram473_run64_eq : (box27686_25_gram473_run32.bind (run row27686Orientation.signs 17 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b8)) = box27686_25_gram473_run64 := by decide +kernel

private theorem box27686_25_gram473_run : box27686_25_gram472_left.bind (run row27686Orientation.signs 81 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a184715471537197314031a940984084a787a382a380a38493a273827352738173a0738073a9539853765395439143635287a175a154a1a471a371537143717031) = box27686_25_gram473_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a184715471537197314031a940984084a787a382a380a38493a273827352738173a0738073a9539853765395439143635287a175a154a1a471a371537143717031 box27686_25_gram473_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a1 box27686_25_gram473_run32_eq (box27686_25_gram473_run64_eq))

def box27686_25_gram473 : Tree 12 := .close 81 0x409898b696a59574a69380739753956287a19671847163718621a940984086b996b861a592a390a38493a9839783827381738073a6536352763287a19671847186217621a9409840914061a590a38493a9839783527381738073a6536352763287a184715471537197314031a940984084a787a382a380a38493a273827352738173a0738073a9539853765395439143635287a175a154a1a471a371537143717031
private theorem box27686_25_gram473_checked : box27686_25_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram473_run (by decide +kernel)

private def box27686_25_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram472_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a384938473a2738273817321738073985395436352763270328571547153714031a6212130321061a587a3a27352732173a6539143635287a175a1a371537143717031))).map Grid.toRows)
private def box27686_25_gram474_run0 : Option (Grid 12) := box27686_25_gram474_run0Rows.map Grid.ofRows
private theorem box27686_25_gram474_run0_eq : (box27686_25_gram472_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a384938473a2738273817321738073985395436352763270328571547153714031a6212130321061a587a3a27352732173a6539143635287a175a1a371537143717031)) = box27686_25_gram474_run0 := by decide +kernel

private def box27686_25_gram474_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram474_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a38493))).map Grid.toRows)
private def box27686_25_gram474_run32 : Option (Grid 12) := box27686_25_gram474_run32Rows.map Grid.ofRows
private theorem box27686_25_gram474_run32_eq : (box27686_25_gram474_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a38493)) = box27686_25_gram474_run32 := by decide +kernel

private def box27686_25_gram474_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram474_run32.bind (run row27686Orientation.signs 8 0x63b996b8b39898b66352967186217621))).map Grid.toRows)
private def box27686_25_gram474_run64 : Option (Grid 12) := box27686_25_gram474_run64Rows.map Grid.ofRows
private theorem box27686_25_gram474_run64_eq : (box27686_25_gram474_run32.bind (run row27686Orientation.signs 8 0x63b996b8b39898b66352967186217621)) = box27686_25_gram474_run64 := by decide +kernel

private theorem box27686_25_gram474_run : box27686_25_gram472_right.bind (run row27686Orientation.signs 72 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a384938473a2738273817321738073985395436352763270328571547153714031a6212130321061a587a3a27352732173a6539143635287a175a1a371537143717031) = box27686_25_gram474_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a384938473a2738273817321738073985395436352763270328571547153714031a6212130321061a587a3a27352732173a6539143635287a175a1a371537143717031 box27686_25_gram474_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a38493 box27686_25_gram474_run32_eq (box27686_25_gram474_run64_eq))

def box27686_25_gram474 : Tree 12 := .close 72 0x63b996b8b39898b6635296718621762198402130321096b898b661a582a38493a273827352738173217380737632703287a19671847153719731a62186217621984091402130321061a575a382a384938473a2738273817321738073985395436352763270328571547153714031a6212130321061a587a3a27352732173a6539143635287a175a1a371537143717031
private theorem box27686_25_gram474_checked : box27686_25_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram472_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram474_run (by decide +kernel)

def box27686_25_gram472 : Tree 12 := .split 12 0x857352737653537121303210957487a175a154a121303210 1 7 (-61157902896872) box27686_25_gram473 box27686_25_gram474
private theorem box27686_25_gram472_checked : box27686_25_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram468_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram472_run box27686_25_gram472_left_eq box27686_25_gram472_right_eq box27686_25_gram473_checked box27686_25_gram474_checked

def box27686_25_gram468 : Tree 12 := .split 19 0x2173213032102173974021303210217363727032213032102173403121303210217343717031 1 10 (106521794291261) box27686_25_gram469 box27686_25_gram472
private theorem box27686_25_gram468_checked : box27686_25_gram468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram467_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram468_run box27686_25_gram468_left_eq box27686_25_gram468_right_eq box27686_25_gram469_checked box27686_25_gram472_checked

private def box27686_25_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram467_right.bind (run row27686Orientation.signs 14 0x21303210217332102173213032102173703240312130321021734371))).map Grid.toRows)
private def box27686_25_gram475_run0 : Option (Grid 12) := box27686_25_gram475_run0Rows.map Grid.ofRows
private theorem box27686_25_gram475_run0_eq : (box27686_25_gram467_right.bind (run row27686Orientation.signs 14 0x21303210217332102173213032102173703240312130321021734371)) = box27686_25_gram475_run0 := by decide +kernel

private theorem box27686_25_gram475_run : box27686_25_gram467_right.bind (run row27686Orientation.signs 14 0x21303210217332102173213032102173703240312130321021734371) = box27686_25_gram475_run0 :=
  box27686_25_gram475_run0_eq

private def box27686_25_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram475_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram475_left : Option (Grid 12) := box27686_25_gram475_leftRows.map Grid.ofRows
private theorem box27686_25_gram475_left_eq : splitChild? row27686Orientation.signs box27686_25_gram475_run0 0 0 1 10 (106521794291261) false = box27686_25_gram475_left := by decide +kernel

private def box27686_25_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram475_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram475_right : Option (Grid 12) := box27686_25_gram475_rightRows.map Grid.ofRows
private theorem box27686_25_gram475_right_eq : splitChild? row27686Orientation.signs box27686_25_gram475_run0 0 0 1 10 (106521794291261) true = box27686_25_gram475_right := by decide +kernel

private def box27686_25_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram475_left.bind (run row27686Orientation.signs 32 0x82738173807387a18471817387a1817387a18493817387a198408173807387a184a161a584738173a653635287a15273817387a153712130321081732173637287a175a1a37121303210))).map Grid.toRows)
private def box27686_25_gram476_run0 : Option (Grid 12) := box27686_25_gram476_run0Rows.map Grid.ofRows
private theorem box27686_25_gram476_run0_eq : (box27686_25_gram475_left.bind (run row27686Orientation.signs 32 0x82738173807387a18471817387a1817387a18493817387a198408173807387a184a161a584738173a653635287a15273817387a153712130321081732173637287a175a1a37121303210)) = box27686_25_gram476_run0 := by decide +kernel

private def box27686_25_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram476_run0.bind (run row27686Orientation.signs 5 0x82738173807387a18471))).map Grid.toRows)
private def box27686_25_gram476_run32 : Option (Grid 12) := box27686_25_gram476_run32Rows.map Grid.ofRows
private theorem box27686_25_gram476_run32_eq : (box27686_25_gram476_run0.bind (run row27686Orientation.signs 5 0x82738173807387a18471)) = box27686_25_gram476_run32 := by decide +kernel

private theorem box27686_25_gram476_run : box27686_25_gram475_left.bind (run row27686Orientation.signs 37 0x82738173807387a18471817387a1817387a18493817387a198408173807387a184a161a584738173a653635287a15273817387a153712130321081732173637287a175a1a37121303210) = box27686_25_gram476_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x82738173807387a18471817387a1817387a18493817387a198408173807387a184a161a584738173a653635287a15273817387a153712130321081732173637287a175a1a37121303210 box27686_25_gram476_run0_eq (box27686_25_gram476_run32_eq)

private def box27686_25_gram476_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram476_run32 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram476_left : Option (Grid 12) := box27686_25_gram476_leftRows.map Grid.ofRows
private theorem box27686_25_gram476_left_eq : splitChild? row27686Orientation.signs box27686_25_gram476_run32 0 0 1 7 (-61157902896872) false = box27686_25_gram476_left := by decide +kernel

private def box27686_25_gram476_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram476_run32 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram476_right : Option (Grid 12) := box27686_25_gram476_rightRows.map Grid.ofRows
private theorem box27686_25_gram476_right_eq : splitChild? row27686Orientation.signs box27686_25_gram476_run32 0 0 1 7 (-61157902896872) true = box27686_25_gram476_right := by decide +kernel

private def box27686_25_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram476_left.bind (run row27686Orientation.signs 32 0xa9659574a69397839573635287a1a9719671973196b861a5a6859174a9839783857352738173a65376539843635287a185a175a184715471a3716371537143718621))).map Grid.toRows)
private def box27686_25_gram477_run0 : Option (Grid 12) := box27686_25_gram477_run0Rows.map Grid.ofRows
private theorem box27686_25_gram477_run0_eq : (box27686_25_gram476_left.bind (run row27686Orientation.signs 32 0xa9659574a69397839573635287a1a9719671973196b861a5a6859174a9839783857352738173a65376539843635287a185a175a184715471a3716371537143718621)) = box27686_25_gram477_run0 := by decide +kernel

private def box27686_25_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram477_run0.bind (run row27686Orientation.signs 1 0xa965))).map Grid.toRows)
private def box27686_25_gram477_run32 : Option (Grid 12) := box27686_25_gram477_run32Rows.map Grid.ofRows
private theorem box27686_25_gram477_run32_eq : (box27686_25_gram477_run0.bind (run row27686Orientation.signs 1 0xa965)) = box27686_25_gram477_run32 := by decide +kernel

private theorem box27686_25_gram477_run : box27686_25_gram476_left.bind (run row27686Orientation.signs 33 0xa9659574a69397839573635287a1a9719671973196b861a5a6859174a9839783857352738173a65376539843635287a185a175a184715471a3716371537143718621) = box27686_25_gram477_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa9659574a69397839573635287a1a9719671973196b861a5a6859174a9839783857352738173a65376539843635287a185a175a184715471a3716371537143718621 box27686_25_gram477_run0_eq (box27686_25_gram477_run32_eq)

def box27686_25_gram477 : Tree 12 := .close 33 0xa9659574a69397839573635287a1a9719671973196b861a5a6859174a9839783857352738173a65376539843635287a185a175a184715471a3716371537143718621
private theorem box27686_25_gram477_checked : box27686_25_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram476_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram477_run (by decide +kernel)

private def box27686_25_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram476_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b661a5827381732173a653635287a19671537197318621762198402130321096b861a591748493978382735273817321738073a6537653635287a175a18471a37153714371703186219840))).map Grid.toRows)
private def box27686_25_gram478_run0 : Option (Grid 12) := box27686_25_gram478_run0Rows.map Grid.ofRows
private theorem box27686_25_gram478_run0_eq : (box27686_25_gram476_right.bind (run row27686Orientation.signs 32 0x86212130321086b996b898b661a5827381732173a653635287a19671537197318621762198402130321096b861a591748493978382735273817321738073a6537653635287a175a18471a37153714371703186219840)) = box27686_25_gram478_run0 := by decide +kernel

private def box27686_25_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram478_run0.bind (run row27686Orientation.signs 11 0x86212130321086b996b898b661a5827381732173a653))).map Grid.toRows)
private def box27686_25_gram478_run32 : Option (Grid 12) := box27686_25_gram478_run32Rows.map Grid.ofRows
private theorem box27686_25_gram478_run32_eq : (box27686_25_gram478_run0.bind (run row27686Orientation.signs 11 0x86212130321086b996b898b661a5827381732173a653)) = box27686_25_gram478_run32 := by decide +kernel

private theorem box27686_25_gram478_run : box27686_25_gram476_right.bind (run row27686Orientation.signs 43 0x86212130321086b996b898b661a5827381732173a653635287a19671537197318621762198402130321096b861a591748493978382735273817321738073a6537653635287a175a18471a37153714371703186219840) = box27686_25_gram478_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86212130321086b996b898b661a5827381732173a653635287a19671537197318621762198402130321096b861a591748493978382735273817321738073a6537653635287a175a18471a37153714371703186219840 box27686_25_gram478_run0_eq (box27686_25_gram478_run32_eq)

def box27686_25_gram478 : Tree 12 := .close 43 0x86212130321086b996b898b661a5827381732173a653635287a19671537197318621762198402130321096b861a591748493978382735273817321738073a6537653635287a175a18471a37153714371703186219840
private theorem box27686_25_gram478_checked : box27686_25_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram476_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram478_run (by decide +kernel)

def box27686_25_gram476 : Tree 12 := .split 37 0x82738173807387a18471817387a1817387a18493817387a198408173807387a184a161a584738173a653635287a15273817387a153712130321081732173637287a175a1a37121303210 1 7 (-61157902896872) box27686_25_gram477 box27686_25_gram478
private theorem box27686_25_gram476_checked : box27686_25_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram475_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram476_run box27686_25_gram476_left_eq box27686_25_gram476_right_eq box27686_25_gram477_checked box27686_25_gram478_checked

private def box27686_25_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram475_right.bind (run row27686Orientation.signs 8 0x32102173637287a175a1a94121303210))).map Grid.toRows)
private def box27686_25_gram479_run0 : Option (Grid 12) := box27686_25_gram479_run0Rows.map Grid.ofRows
private theorem box27686_25_gram479_run0_eq : (box27686_25_gram475_right.bind (run row27686Orientation.signs 8 0x32102173637287a175a1a94121303210)) = box27686_25_gram479_run0 := by decide +kernel

private theorem box27686_25_gram479_run : box27686_25_gram475_right.bind (run row27686Orientation.signs 8 0x32102173637287a175a1a94121303210) = box27686_25_gram479_run0 :=
  box27686_25_gram479_run0_eq

private def box27686_25_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram479_run0 0 0 1 7 (-61157902896872) false).map Grid.toRows)
private def box27686_25_gram479_left : Option (Grid 12) := box27686_25_gram479_leftRows.map Grid.ofRows
private theorem box27686_25_gram479_left_eq : splitChild? row27686Orientation.signs box27686_25_gram479_run0 0 0 1 7 (-61157902896872) false = box27686_25_gram479_left := by decide +kernel

private def box27686_25_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram479_run0 0 0 1 7 (-61157902896872) true).map Grid.toRows)
private def box27686_25_gram479_right : Option (Grid 12) := box27686_25_gram479_rightRows.map Grid.ofRows
private theorem box27686_25_gram479_right_eq : splitChild? row27686Orientation.signs box27686_25_gram479_run0 0 0 1 7 (-61157902896872) true = box27686_25_gram479_right := by decide +kernel

private def box27686_25_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram479_left.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a983978382735273817321738073a6537653635287a184715471537197314031a9409840321084a787a380a3527381732173a0738073914387a175a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_25_gram480_run0 : Option (Grid 12) := box27686_25_gram480_run0Rows.map Grid.ofRows
private theorem box27686_25_gram480_run0_eq : (box27686_25_gram479_left.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a983978382735273817321738073a6537653635287a184715471537197314031a9409840321084a787a380a3527381732173a0738073914387a175a1a4718471a3716371537143717031)) = box27686_25_gram480_run0 := by decide +kernel

private def box27686_25_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram480_run0.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a9839783827352738173))).map Grid.toRows)
private def box27686_25_gram480_run32 : Option (Grid 12) := box27686_25_gram480_run32Rows.map Grid.ofRows
private theorem box27686_25_gram480_run32_eq : (box27686_25_gram480_run0.bind (run row27686Orientation.signs 32 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a9839783827352738173)) = box27686_25_gram480_run32 := by decide +kernel

private def box27686_25_gram480_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram480_run32.bind (run row27686Orientation.signs 20 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940))).map Grid.toRows)
private def box27686_25_gram480_run64 : Option (Grid 12) := box27686_25_gram480_run64Rows.map Grid.ofRows
private theorem box27686_25_gram480_run64_eq : (box27686_25_gram480_run32.bind (run row27686Orientation.signs 20 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940)) = box27686_25_gram480_run64 := by decide +kernel

private theorem box27686_25_gram480_run : box27686_25_gram479_left.bind (run row27686Orientation.signs 84 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a983978382735273817321738073a6537653635287a184715471537197314031a9409840321084a787a380a3527381732173a0738073914387a175a1a4718471a3716371537143717031) = box27686_25_gram480_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a983978382735273817321738073a6537653635287a184715471537197314031a9409840321084a787a380a3527381732173a0738073914387a175a1a4718471a3716371537143717031 box27686_25_gram480_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a9839783827352738173 box27686_25_gram480_run32_eq (box27686_25_gram480_run64_eq))

def box27686_25_gram480 : Tree 12 := .close 84 0x529696a5957492a3a69397839562635287a19671973196b8917498a397835273817387a18621a940984086b996b861a592a390a38493a983a2738273817321738073a6537653635287a184a196718621a94098409140321061a590a38493a983978382735273817321738073a6537653635287a184715471537197314031a9409840321084a787a380a3527381732173a0738073914387a175a1a4718471a3716371537143717031
private theorem box27686_25_gram480_checked : box27686_25_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram479_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram480_run (by decide +kernel)

private def box27686_25_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram479_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621984091402130321061a582a38493a2738273817321738073a6536352403198402130321084a787a380a352732173a0737653914387a175a1a471a37153714371))).map Grid.toRows)
private def box27686_25_gram481_run0 : Option (Grid 12) := box27686_25_gram481_run0Rows.map Grid.ofRows
private theorem box27686_25_gram481_run0_eq : (box27686_25_gram479_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621984091402130321061a582a38493a2738273817321738073a6536352403198402130321084a787a380a352732173a0737653914387a175a1a471a37153714371)) = box27686_25_gram481_run0 := by decide +kernel

private def box27686_25_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram481_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621))).map Grid.toRows)
private def box27686_25_gram481_run32 : Option (Grid 12) := box27686_25_gram481_run32Rows.map Grid.ofRows
private theorem box27686_25_gram481_run32_eq : (box27686_25_gram481_run0.bind (run row27686Orientation.signs 22 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621)) = box27686_25_gram481_run32 := by decide +kernel

private theorem box27686_25_gram481_run : box27686_25_gram479_right.bind (run row27686Orientation.signs 54 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621984091402130321061a582a38493a2738273817321738073a6536352403198402130321084a787a380a352732173a0737653914387a175a1a471a37153714371) = box27686_25_gram481_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621984091402130321061a582a38493a2738273817321738073a6536352403198402130321084a787a380a352732173a0737653914387a175a1a471a37153714371 box27686_25_gram481_run0_eq (box27686_25_gram481_run32_eq)

def box27686_25_gram481 : Tree 12 := .close 54 0x86b996b898b696718621762198402130321096b861a584938273817321738073763287a184719731a6218621984091402130321061a582a38493a2738273817321738073a6536352403198402130321084a787a380a352732173a0737653914387a175a1a471a37153714371
private theorem box27686_25_gram481_checked : box27686_25_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram479_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram481_run (by decide +kernel)

def box27686_25_gram479 : Tree 12 := .split 8 0x32102173637287a175a1a94121303210 1 7 (-61157902896872) box27686_25_gram480 box27686_25_gram481
private theorem box27686_25_gram479_checked : box27686_25_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram475_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram479_run box27686_25_gram479_left_eq box27686_25_gram479_right_eq box27686_25_gram480_checked box27686_25_gram481_checked

def box27686_25_gram475 : Tree 12 := .split 14 0x21303210217332102173213032102173703240312130321021734371 1 10 (106521794291261) box27686_25_gram476 box27686_25_gram479
private theorem box27686_25_gram475_checked : box27686_25_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram467_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram475_run box27686_25_gram475_left_eq box27686_25_gram475_right_eq box27686_25_gram476_checked box27686_25_gram479_checked

def box27686_25_gram467 : Tree 12 := .split 4 0x43a787a3a471a371 3 7 (7877775931097) box27686_25_gram468 box27686_25_gram475
theorem box27686_25_gram467_checked : box27686_25_gram467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram459_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram467_run box27686_25_gram467_left_eq box27686_25_gram467_right_eq box27686_25_gram468_checked box27686_25_gram475_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
