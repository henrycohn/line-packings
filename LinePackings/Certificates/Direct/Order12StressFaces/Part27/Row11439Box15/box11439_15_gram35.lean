module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box15.Bounds

/-! # Gram checks for row 11439 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11439_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram34_left.bind (run row11439Orientation.signs 3 0x85a3a7534253))).map Grid.toRows)
private def box11439_15_gram35_run0 : Option (Grid 12) := box11439_15_gram35_run0Rows.map Grid.ofRows
private theorem box11439_15_gram35_run0_eq : (box11439_15_gram34_left.bind (run row11439Orientation.signs 3 0x85a3a7534253)) = box11439_15_gram35_run0 := by decide +kernel

private theorem box11439_15_gram35_run : box11439_15_gram34_left.bind (run row11439Orientation.signs 3 0x85a3a7534253) = box11439_15_gram35_run0 :=
  box11439_15_gram35_run0_eq

private def box11439_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram35_run0 0 0 0 5 (71921929329129) false).map Grid.toRows)
private def box11439_15_gram35_left : Option (Grid 12) := box11439_15_gram35_leftRows.map Grid.ofRows
private theorem box11439_15_gram35_left_eq : splitChild? row11439Orientation.signs box11439_15_gram35_run0 0 0 0 5 (71921929329129) false = box11439_15_gram35_left := by decide +kernel

private def box11439_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram35_run0 0 0 0 5 (71921929329129) true).map Grid.toRows)
private def box11439_15_gram35_right : Option (Grid 12) := box11439_15_gram35_rightRows.map Grid.ofRows
private theorem box11439_15_gram35_right_eq : splitChild? row11439Orientation.signs box11439_15_gram35_run0 0 0 0 5 (71921929329129) true = box11439_15_gram35_right := by decide +kernel

private def box11439_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram35_left.bind (run row11439Orientation.signs 22 0xa152a2515120a152a271a72121303210a152a27121303210a152a271a1838150213051203210213032102150))).map Grid.toRows)
private def box11439_15_gram36_run0 : Option (Grid 12) := box11439_15_gram36_run0Rows.map Grid.ofRows
private theorem box11439_15_gram36_run0_eq : (box11439_15_gram35_left.bind (run row11439Orientation.signs 22 0xa152a2515120a152a271a72121303210a152a27121303210a152a271a1838150213051203210213032102150)) = box11439_15_gram36_run0 := by decide +kernel

private theorem box11439_15_gram36_run : box11439_15_gram35_left.bind (run row11439Orientation.signs 22 0xa152a2515120a152a271a72121303210a152a27121303210a152a271a1838150213051203210213032102150) = box11439_15_gram36_run0 :=
  box11439_15_gram36_run0_eq

private def box11439_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram36_run0 0 0 3 10 (-142265425513501) false).map Grid.toRows)
private def box11439_15_gram36_left : Option (Grid 12) := box11439_15_gram36_leftRows.map Grid.ofRows
private theorem box11439_15_gram36_left_eq : splitChild? row11439Orientation.signs box11439_15_gram36_run0 0 0 3 10 (-142265425513501) false = box11439_15_gram36_left := by decide +kernel

private def box11439_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram36_run0 0 0 3 10 (-142265425513501) true).map Grid.toRows)
private def box11439_15_gram36_right : Option (Grid 12) := box11439_15_gram36_rightRows.map Grid.ofRows
private theorem box11439_15_gram36_right_eq : splitChild? row11439Orientation.signs box11439_15_gram36_run0 0 0 3 10 (-142265425513501) true = box11439_15_gram36_right := by decide +kernel

private def box11439_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram36_left.bind (run row11439Orientation.signs 9 0x52a1a251512051a2a2512130321021a5a183))).map Grid.toRows)
private def box11439_15_gram37_run0 : Option (Grid 12) := box11439_15_gram37_run0Rows.map Grid.ofRows
private theorem box11439_15_gram37_run0_eq : (box11439_15_gram36_left.bind (run row11439Orientation.signs 9 0x52a1a251512051a2a2512130321021a5a183)) = box11439_15_gram37_run0 := by decide +kernel

private theorem box11439_15_gram37_run : box11439_15_gram36_left.bind (run row11439Orientation.signs 9 0x52a1a251512051a2a2512130321021a5a183) = box11439_15_gram37_run0 :=
  box11439_15_gram37_run0_eq

def box11439_15_gram37 : Tree 12 := .close 9 0x52a1a251512051a2a2512130321021a5a183
private theorem box11439_15_gram37_checked : box11439_15_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram37_run (by decide +kernel)

private def box11439_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram36_right.bind (run row11439Orientation.signs 7 0x52a1a2512130321021a551a3a183))).map Grid.toRows)
private def box11439_15_gram38_run0 : Option (Grid 12) := box11439_15_gram38_run0Rows.map Grid.ofRows
private theorem box11439_15_gram38_run0_eq : (box11439_15_gram36_right.bind (run row11439Orientation.signs 7 0x52a1a2512130321021a551a3a183)) = box11439_15_gram38_run0 := by decide +kernel

private theorem box11439_15_gram38_run : box11439_15_gram36_right.bind (run row11439Orientation.signs 7 0x52a1a2512130321021a551a3a183) = box11439_15_gram38_run0 :=
  box11439_15_gram38_run0_eq

def box11439_15_gram38 : Tree 12 := .close 7 0x52a1a2512130321021a551a3a183
private theorem box11439_15_gram38_checked : box11439_15_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram38_run (by decide +kernel)

def box11439_15_gram36 : Tree 12 := .split 22 0xa152a2515120a152a271a72121303210a152a27121303210a152a271a1838150213051203210213032102150 3 10 (-142265425513501) box11439_15_gram37 box11439_15_gram38
private theorem box11439_15_gram36_checked : box11439_15_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram35_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram36_run box11439_15_gram36_left_eq box11439_15_gram36_right_eq box11439_15_gram37_checked box11439_15_gram38_checked

private def box11439_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram35_right.bind (run row11439Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11439_15_gram39_run0 : Option (Grid 12) := box11439_15_gram39_run0Rows.map Grid.ofRows
private theorem box11439_15_gram39_run0_eq : (box11439_15_gram35_right.bind (run row11439Orientation.signs 1 0x5130)) = box11439_15_gram39_run0 := by decide +kernel

private theorem box11439_15_gram39_run : box11439_15_gram35_right.bind (run row11439Orientation.signs 1 0x5130) = box11439_15_gram39_run0 :=
  box11439_15_gram39_run0_eq

private def box11439_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram39_run0 0 0 3 10 (-142265425513501) false).map Grid.toRows)
private def box11439_15_gram39_left : Option (Grid 12) := box11439_15_gram39_leftRows.map Grid.ofRows
private theorem box11439_15_gram39_left_eq : splitChild? row11439Orientation.signs box11439_15_gram39_run0 0 0 3 10 (-142265425513501) false = box11439_15_gram39_left := by decide +kernel

private def box11439_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram39_run0 0 0 3 10 (-142265425513501) true).map Grid.toRows)
private def box11439_15_gram39_right : Option (Grid 12) := box11439_15_gram39_rightRows.map Grid.ofRows
private theorem box11439_15_gram39_right_eq : splitChild? row11439Orientation.signs box11439_15_gram39_run0 0 0 3 10 (-142265425513501) true = box11439_15_gram39_right := by decide +kernel

private def box11439_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram39_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753))).map Grid.toRows)
private def box11439_15_gram40_run0 : Option (Grid 12) := box11439_15_gram40_run0Rows.map Grid.ofRows
private theorem box11439_15_gram40_run0_eq : (box11439_15_gram39_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753)) = box11439_15_gram40_run0 := by decide +kernel

private theorem box11439_15_gram40_run : box11439_15_gram39_left.bind (run row11439Orientation.signs 10 0xa052a27121303270a1837083815087a385a3a753) = box11439_15_gram40_run0 :=
  box11439_15_gram40_run0_eq

private def box11439_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram40_run0 0 0 3 5 (-93262376314769) false).map Grid.toRows)
private def box11439_15_gram40_left : Option (Grid 12) := box11439_15_gram40_leftRows.map Grid.ofRows
private theorem box11439_15_gram40_left_eq : splitChild? row11439Orientation.signs box11439_15_gram40_run0 0 0 3 5 (-93262376314769) false = box11439_15_gram40_left := by decide +kernel

private def box11439_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram40_run0 0 0 3 5 (-93262376314769) true).map Grid.toRows)
private def box11439_15_gram40_right : Option (Grid 12) := box11439_15_gram40_rightRows.map Grid.ofRows
private theorem box11439_15_gram40_right_eq : splitChild? row11439Orientation.signs box11439_15_gram40_run0 0 0 3 5 (-93262376314769) true = box11439_15_gram40_right := by decide +kernel

private def box11439_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram40_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530))).map Grid.toRows)
private def box11439_15_gram41_run0 : Option (Grid 12) := box11439_15_gram41_run0Rows.map Grid.ofRows
private theorem box11439_15_gram41_run0_eq : (box11439_15_gram40_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530)) = box11439_15_gram41_run0 := by decide +kernel

private theorem box11439_15_gram41_run : box11439_15_gram40_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530) = box11439_15_gram41_run0 :=
  box11439_15_gram41_run0_eq

def box11439_15_gram41 : Tree 12 := .close 6 0x50a8a085a083a07380538530
private theorem box11439_15_gram41_checked : box11439_15_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram41_run (by decide +kernel)

private def box11439_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram40_right.bind (run row11439Orientation.signs 27 0x213021508230321072a5a18351835083657240a1a271215081302130a1835183a0838053a052a2713270815085a3a0738073a7537053))).map Grid.toRows)
private def box11439_15_gram42_run0 : Option (Grid 12) := box11439_15_gram42_run0Rows.map Grid.ofRows
private theorem box11439_15_gram42_run0_eq : (box11439_15_gram40_right.bind (run row11439Orientation.signs 27 0x213021508230321072a5a18351835083657240a1a271215081302130a1835183a0838053a052a2713270815085a3a0738073a7537053)) = box11439_15_gram42_run0 := by decide +kernel

private theorem box11439_15_gram42_run : box11439_15_gram40_right.bind (run row11439Orientation.signs 27 0x213021508230321072a5a18351835083657240a1a271215081302130a1835183a0838053a052a2713270815085a3a0738073a7537053) = box11439_15_gram42_run0 :=
  box11439_15_gram42_run0_eq

private def box11439_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram42_run0 0 0 0 5 (92546500347340) false).map Grid.toRows)
private def box11439_15_gram42_left : Option (Grid 12) := box11439_15_gram42_leftRows.map Grid.ofRows
private theorem box11439_15_gram42_left_eq : splitChild? row11439Orientation.signs box11439_15_gram42_run0 0 0 0 5 (92546500347340) false = box11439_15_gram42_left := by decide +kernel

private def box11439_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram42_run0 0 0 0 5 (92546500347340) true).map Grid.toRows)
private def box11439_15_gram42_right : Option (Grid 12) := box11439_15_gram42_rightRows.map Grid.ofRows
private theorem box11439_15_gram42_right_eq : splitChild? row11439Orientation.signs box11439_15_gram42_run0 0 0 0 5 (92546500347340) true = box11439_15_gram42_right := by decide +kernel

private def box11439_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram42_left.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a0837083807387537453743270324321402185a09280425021502130a71032109054518380738753703240a1a2718231402185a09580213032109054a05380536452a0524250215021303210))).map Grid.toRows)
private def box11439_15_gram43_run0 : Option (Grid 12) := box11439_15_gram43_run0Rows.map Grid.ofRows
private theorem box11439_15_gram43_run0_eq : (box11439_15_gram42_left.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a0837083807387537453743270324321402185a09280425021502130a71032109054518380738753703240a1a2718231402185a09580213032109054a05380536452a0524250215021303210)) = box11439_15_gram43_run0 := by decide +kernel

private def box11439_15_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram43_run0.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a08370838073875374537432))).map Grid.toRows)
private def box11439_15_gram43_run32 : Option (Grid 12) := box11439_15_gram43_run32Rows.map Grid.ofRows
private theorem box11439_15_gram43_run32_eq : (box11439_15_gram43_run0.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a08370838073875374537432)) = box11439_15_gram43_run32 := by decide +kernel

private def box11439_15_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram43_run32.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210))).map Grid.toRows)
private def box11439_15_gram43_run64 : Option (Grid 12) := box11439_15_gram43_run64Rows.map Grid.ofRows
private theorem box11439_15_gram43_run64_eq : (box11439_15_gram43_run32.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210)) = box11439_15_gram43_run64 := by decide +kernel

private def box11439_15_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram43_run64.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032))).map Grid.toRows)
private def box11439_15_gram43_run96 : Option (Grid 12) := box11439_15_gram43_run96Rows.map Grid.ofRows
private theorem box11439_15_gram43_run96_eq : (box11439_15_gram43_run64.bind (run row11439Orientation.signs 32 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032)) = box11439_15_gram43_run96 := by decide +kernel

private def box11439_15_gram43_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram43_run96.bind (run row11439Orientation.signs 17 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a475))).map Grid.toRows)
private def box11439_15_gram43_run128 : Option (Grid 12) := box11439_15_gram43_run128Rows.map Grid.ofRows
private theorem box11439_15_gram43_run128_eq : (box11439_15_gram43_run96.bind (run row11439Orientation.signs 17 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a475)) = box11439_15_gram43_run128 := by decide +kernel

private theorem box11439_15_gram43_run : box11439_15_gram42_left.bind (run row11439Orientation.signs 145 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a0837083807387537453743270324321402185a09280425021502130a71032109054518380738753703240a1a2718231402185a09580213032109054a05380536452a0524250215021303210) = box11439_15_gram43_run128 :=
  run_from_eq row11439Orientation.signs 32 113 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a0837083807387537453743270324321402185a09280425021502130a71032109054518380738753703240a1a2718231402185a09580213032109054a05380536452a0524250215021303210 box11439_15_gram43_run0_eq (run_from_eq row11439Orientation.signs 32 81 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a08370838073875374537432 box11439_15_gram43_run32_eq (run_from_eq row11439Orientation.signs 32 49 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210 box11439_15_gram43_run64_eq (run_from_eq row11439Orientation.signs 32 17 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032 box11439_15_gram43_run96_eq (box11439_15_gram43_run128_eq))))

def box11439_15_gram43 : Tree 12 := .close 145 0x82949263964392439382843242a192418231432184a02130321093a863a882a6a47563a421a48073875392439143a04386a29372853274326432703242a140a1a24182314321402186502130a710321072a5a47563a421a474538253653264327032603242a1a241432185a021502130a7104210321072a5a47563a45183807387537453a0436372a1526432703240a1a2414321402185a0215021305120a7104210321072a5a47563a45183807387537453a04363726072703240a14321402185a04250a150215021305120a710321072a5a4755183a0837083807387537453743270324321402185a09280425021502130a71032109054518380738753703240a1a2718231402185a09580213032109054a05380536452a0524250215021303210
private theorem box11439_15_gram43_checked : box11439_15_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram43_run (by decide +kernel)

private def box11439_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram42_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530))).map Grid.toRows)
private def box11439_15_gram44_run0 : Option (Grid 12) := box11439_15_gram44_run0Rows.map Grid.ofRows
private theorem box11439_15_gram44_run0_eq : (box11439_15_gram42_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530)) = box11439_15_gram44_run0 := by decide +kernel

private theorem box11439_15_gram44_run : box11439_15_gram42_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530) = box11439_15_gram44_run0 :=
  box11439_15_gram44_run0_eq

def box11439_15_gram44 : Tree 12 := .close 5 0xa085a0838053a0528530
private theorem box11439_15_gram44_checked : box11439_15_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram44_run (by decide +kernel)

def box11439_15_gram42 : Tree 12 := .split 27 0x213021508230321072a5a18351835083657240a1a271215081302130a1835183a0838053a052a2713270815085a3a0738073a7537053 0 5 (92546500347340) box11439_15_gram43 box11439_15_gram44
private theorem box11439_15_gram42_checked : box11439_15_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram40_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram42_run box11439_15_gram42_left_eq box11439_15_gram42_right_eq box11439_15_gram43_checked box11439_15_gram44_checked

def box11439_15_gram40 : Tree 12 := .split 10 0xa052a27121303270a1837083815087a385a3a753 3 5 (-93262376314769) box11439_15_gram41 box11439_15_gram42
private theorem box11439_15_gram40_checked : box11439_15_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram40_run box11439_15_gram40_left_eq box11439_15_gram40_right_eq box11439_15_gram41_checked box11439_15_gram42_checked

private def box11439_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram39_right.bind (run row11439Orientation.signs 4 0x708387a385a3a753))).map Grid.toRows)
private def box11439_15_gram45_run0 : Option (Grid 12) := box11439_15_gram45_run0Rows.map Grid.ofRows
private theorem box11439_15_gram45_run0_eq : (box11439_15_gram39_right.bind (run row11439Orientation.signs 4 0x708387a385a3a753)) = box11439_15_gram45_run0 := by decide +kernel

private theorem box11439_15_gram45_run : box11439_15_gram39_right.bind (run row11439Orientation.signs 4 0x708387a385a3a753) = box11439_15_gram45_run0 :=
  box11439_15_gram45_run0_eq

private def box11439_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram45_run0 0 0 3 5 (-93262376314769) false).map Grid.toRows)
private def box11439_15_gram45_left : Option (Grid 12) := box11439_15_gram45_leftRows.map Grid.ofRows
private theorem box11439_15_gram45_left_eq : splitChild? row11439Orientation.signs box11439_15_gram45_run0 0 0 3 5 (-93262376314769) false = box11439_15_gram45_left := by decide +kernel

private def box11439_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram45_run0 0 0 3 5 (-93262376314769) true).map Grid.toRows)
private def box11439_15_gram45_right : Option (Grid 12) := box11439_15_gram45_rightRows.map Grid.ofRows
private theorem box11439_15_gram45_right_eq : splitChild? row11439Orientation.signs box11439_15_gram45_run0 0 0 3 5 (-93262376314769) true = box11439_15_gram45_right := by decide +kernel

private def box11439_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram45_left.bind (run row11439Orientation.signs 13 0x80a5a085a052a27185a3a183a0835083a073a753805381508530))).map Grid.toRows)
private def box11439_15_gram46_run0 : Option (Grid 12) := box11439_15_gram46_run0Rows.map Grid.ofRows
private theorem box11439_15_gram46_run0_eq : (box11439_15_gram45_left.bind (run row11439Orientation.signs 13 0x80a5a085a052a27185a3a183a0835083a073a753805381508530)) = box11439_15_gram46_run0 := by decide +kernel

private theorem box11439_15_gram46_run : box11439_15_gram45_left.bind (run row11439Orientation.signs 13 0x80a5a085a052a27185a3a183a0835083a073a753805381508530) = box11439_15_gram46_run0 :=
  box11439_15_gram46_run0_eq

def box11439_15_gram46 : Tree 12 := .close 13 0x80a5a085a052a27185a3a183a0835083a073a753805381508530
private theorem box11439_15_gram46_checked : box11439_15_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box11439_15_gram46_run (by decide +kernel)

private def box11439_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram45_right.bind (run row11439Orientation.signs 32 0x72a12130321021a7a172a1525132a271324121507230713021304320a71032a570a5a183a05240a1a271327081702130a18351837083a07380738753a05232708150a27585a37083a75387537053))).map Grid.toRows)
private def box11439_15_gram47_run0 : Option (Grid 12) := box11439_15_gram47_run0Rows.map Grid.ofRows
private theorem box11439_15_gram47_run0_eq : (box11439_15_gram45_right.bind (run row11439Orientation.signs 32 0x72a12130321021a7a172a1525132a271324121507230713021304320a71032a570a5a183a05240a1a271327081702130a18351837083a07380738753a05232708150a27585a37083a75387537053)) = box11439_15_gram47_run0 := by decide +kernel

private def box11439_15_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_gram47_run0.bind (run row11439Orientation.signs 7 0x72a12130321021a7a172a1525132))).map Grid.toRows)
private def box11439_15_gram47_run32 : Option (Grid 12) := box11439_15_gram47_run32Rows.map Grid.ofRows
private theorem box11439_15_gram47_run32_eq : (box11439_15_gram47_run0.bind (run row11439Orientation.signs 7 0x72a12130321021a7a172a1525132)) = box11439_15_gram47_run32 := by decide +kernel

private theorem box11439_15_gram47_run : box11439_15_gram45_right.bind (run row11439Orientation.signs 39 0x72a12130321021a7a172a1525132a271324121507230713021304320a71032a570a5a183a05240a1a271327081702130a18351837083a07380738753a05232708150a27585a37083a75387537053) = box11439_15_gram47_run32 :=
  run_from_eq row11439Orientation.signs 32 7 0x72a12130321021a7a172a1525132a271324121507230713021304320a71032a570a5a183a05240a1a271327081702130a18351837083a07380738753a05232708150a27585a37083a75387537053 box11439_15_gram47_run0_eq (box11439_15_gram47_run32_eq)

def box11439_15_gram47 : Tree 12 := .close 39 0x72a12130321021a7a172a1525132a271324121507230713021304320a71032a570a5a183a05240a1a271327081702130a18351837083a07380738753a05232708150a27585a37083a75387537053
private theorem box11439_15_gram47_checked : box11439_15_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box11439_15_gram47_run (by decide +kernel)

def box11439_15_gram45 : Tree 12 := .split 4 0x708387a385a3a753 3 5 (-93262376314769) box11439_15_gram46 box11439_15_gram47
private theorem box11439_15_gram45_checked : box11439_15_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram45_run box11439_15_gram45_left_eq box11439_15_gram45_right_eq box11439_15_gram46_checked box11439_15_gram47_checked

def box11439_15_gram39 : Tree 12 := .split 1 0x5130 3 10 (-142265425513501) box11439_15_gram40 box11439_15_gram45
private theorem box11439_15_gram39_checked : box11439_15_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box11439_15_gram39_run box11439_15_gram39_left_eq box11439_15_gram39_right_eq box11439_15_gram40_checked box11439_15_gram45_checked

def box11439_15_gram35 : Tree 12 := .split 3 0x85a3a7534253 0 5 (71921929329129) box11439_15_gram36 box11439_15_gram39
theorem box11439_15_gram35_checked : box11439_15_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box11439_15_gram35_run box11439_15_gram35_left_eq box11439_15_gram35_right_eq box11439_15_gram36_checked box11439_15_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
