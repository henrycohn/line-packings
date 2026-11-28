module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box14.Bounds

/-! # Gram checks for row 11439 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_14_gram34_run : box11439_14_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram4_right

private def box11439_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram4_right 0 0 3 5 (-71794378605327) false).map Grid.toRows)
private def box11439_14_gram34_left : Option (Grid 12) := box11439_14_gram34_leftRows.map Grid.ofRows
private theorem box11439_14_gram34_left_eq : splitChild? row11439Orientation.signs box11439_14_gram4_right 0 0 3 5 (-71794378605327) false = box11439_14_gram34_left := by decide +kernel

private def box11439_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram4_right 0 0 3 5 (-71794378605327) true).map Grid.toRows)
private def box11439_14_gram34_right : Option (Grid 12) := box11439_14_gram34_rightRows.map Grid.ofRows
private theorem box11439_14_gram34_right_eq : splitChild? row11439Orientation.signs box11439_14_gram4_right 0 0 3 5 (-71794378605327) true = box11439_14_gram34_right := by decide +kernel

private def box11439_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram34_left.bind (run row11439Orientation.signs 3 0x85a3a7534253))).map Grid.toRows)
private def box11439_14_gram35_run0 : Option (Grid 12) := box11439_14_gram35_run0Rows.map Grid.ofRows
private theorem box11439_14_gram35_run0_eq : (box11439_14_gram34_left.bind (run row11439Orientation.signs 3 0x85a3a7534253)) = box11439_14_gram35_run0 := by decide +kernel

private theorem box11439_14_gram35_run : box11439_14_gram34_left.bind (run row11439Orientation.signs 3 0x85a3a7534253) = box11439_14_gram35_run0 :=
  box11439_14_gram35_run0_eq

private def box11439_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram35_run0 0 0 0 5 (71334599095632) false).map Grid.toRows)
private def box11439_14_gram35_left : Option (Grid 12) := box11439_14_gram35_leftRows.map Grid.ofRows
private theorem box11439_14_gram35_left_eq : splitChild? row11439Orientation.signs box11439_14_gram35_run0 0 0 0 5 (71334599095632) false = box11439_14_gram35_left := by decide +kernel

private def box11439_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram35_run0 0 0 0 5 (71334599095632) true).map Grid.toRows)
private def box11439_14_gram35_right : Option (Grid 12) := box11439_14_gram35_rightRows.map Grid.ofRows
private theorem box11439_14_gram35_right_eq : splitChild? row11439Orientation.signs box11439_14_gram35_run0 0 0 0 5 (71334599095632) true = box11439_14_gram35_right := by decide +kernel

private def box11439_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram35_left.bind (run row11439Orientation.signs 31 0xa1528732a751a25182315120a152213051203210a073a253a271815021303210a152a271213051203210a154a18381508230213051203210213032102150))).map Grid.toRows)
private def box11439_14_gram36_run0 : Option (Grid 12) := box11439_14_gram36_run0Rows.map Grid.ofRows
private theorem box11439_14_gram36_run0_eq : (box11439_14_gram35_left.bind (run row11439Orientation.signs 31 0xa1528732a751a25182315120a152213051203210a073a253a271815021303210a152a271213051203210a154a18381508230213051203210213032102150)) = box11439_14_gram36_run0 := by decide +kernel

private theorem box11439_14_gram36_run : box11439_14_gram35_left.bind (run row11439Orientation.signs 31 0xa1528732a751a25182315120a152213051203210a073a253a271815021303210a152a271213051203210a154a18381508230213051203210213032102150) = box11439_14_gram36_run0 :=
  box11439_14_gram36_run0_eq

private def box11439_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram36_run0 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box11439_14_gram36_left : Option (Grid 12) := box11439_14_gram36_leftRows.map Grid.ofRows
private theorem box11439_14_gram36_left_eq : splitChild? row11439Orientation.signs box11439_14_gram36_run0 0 0 3 10 (-141622774436083) false = box11439_14_gram36_left := by decide +kernel

private def box11439_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram36_run0 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box11439_14_gram36_right : Option (Grid 12) := box11439_14_gram36_rightRows.map Grid.ofRows
private theorem box11439_14_gram36_right_eq : splitChild? row11439Orientation.signs box11439_14_gram36_run0 0 0 3 10 (-141622774436083) true = box11439_14_gram36_right := by decide +kernel

private def box11439_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram36_left.bind (run row11439Orientation.signs 24 0xa751a721713021305120321072a521a570a551a2a152703272a1a751a251a031a7212130321072a521a551a3a783a183))).map Grid.toRows)
private def box11439_14_gram37_run0 : Option (Grid 12) := box11439_14_gram37_run0Rows.map Grid.ofRows
private theorem box11439_14_gram37_run0_eq : (box11439_14_gram36_left.bind (run row11439Orientation.signs 24 0xa751a721713021305120321072a521a570a551a2a152703272a1a751a251a031a7212130321072a521a551a3a783a183)) = box11439_14_gram37_run0 := by decide +kernel

private theorem box11439_14_gram37_run : box11439_14_gram36_left.bind (run row11439Orientation.signs 24 0xa751a721713021305120321072a521a570a551a2a152703272a1a751a251a031a7212130321072a521a551a3a783a183) = box11439_14_gram37_run0 :=
  box11439_14_gram37_run0_eq

def box11439_14_gram37 : Tree 12 := .close 24 0xa751a721713021305120321072a521a570a551a2a152703272a1a751a251a031a7212130321072a521a551a3a783a183
private theorem box11439_14_gram37_checked : box11439_14_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram37_run (by decide +kernel)

private def box11439_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram36_right.bind (run row11439Orientation.signs 7 0x52a1a2512130321021a551a3a183))).map Grid.toRows)
private def box11439_14_gram38_run0 : Option (Grid 12) := box11439_14_gram38_run0Rows.map Grid.ofRows
private theorem box11439_14_gram38_run0_eq : (box11439_14_gram36_right.bind (run row11439Orientation.signs 7 0x52a1a2512130321021a551a3a183)) = box11439_14_gram38_run0 := by decide +kernel

private theorem box11439_14_gram38_run : box11439_14_gram36_right.bind (run row11439Orientation.signs 7 0x52a1a2512130321021a551a3a183) = box11439_14_gram38_run0 :=
  box11439_14_gram38_run0_eq

def box11439_14_gram38 : Tree 12 := .close 7 0x52a1a2512130321021a551a3a183
private theorem box11439_14_gram38_checked : box11439_14_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram38_run (by decide +kernel)

def box11439_14_gram36 : Tree 12 := .split 31 0xa1528732a751a25182315120a152213051203210a073a253a271815021303210a152a271213051203210a154a18381508230213051203210213032102150 3 10 (-141622774436083) box11439_14_gram37 box11439_14_gram38
private theorem box11439_14_gram36_checked : box11439_14_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram36_run box11439_14_gram36_left_eq box11439_14_gram36_right_eq box11439_14_gram37_checked box11439_14_gram38_checked

private def box11439_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram35_right.bind (run row11439Orientation.signs 2 0x70535130))).map Grid.toRows)
private def box11439_14_gram39_run0 : Option (Grid 12) := box11439_14_gram39_run0Rows.map Grid.ofRows
private theorem box11439_14_gram39_run0_eq : (box11439_14_gram35_right.bind (run row11439Orientation.signs 2 0x70535130)) = box11439_14_gram39_run0 := by decide +kernel

private theorem box11439_14_gram39_run : box11439_14_gram35_right.bind (run row11439Orientation.signs 2 0x70535130) = box11439_14_gram39_run0 :=
  box11439_14_gram39_run0_eq

private def box11439_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram39_run0 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box11439_14_gram39_left : Option (Grid 12) := box11439_14_gram39_leftRows.map Grid.ofRows
private theorem box11439_14_gram39_left_eq : splitChild? row11439Orientation.signs box11439_14_gram39_run0 0 0 3 10 (-141622774436083) false = box11439_14_gram39_left := by decide +kernel

private def box11439_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram39_run0 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box11439_14_gram39_right : Option (Grid 12) := box11439_14_gram39_rightRows.map Grid.ofRows
private theorem box11439_14_gram39_right_eq : splitChild? row11439Orientation.signs box11439_14_gram39_run0 0 0 3 10 (-141622774436083) true = box11439_14_gram39_right := by decide +kernel

private def box11439_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram39_left.bind (run row11439Orientation.signs 11 0xa052a27121303270a1837083815093a887a385a3a753))).map Grid.toRows)
private def box11439_14_gram40_run0 : Option (Grid 12) := box11439_14_gram40_run0Rows.map Grid.ofRows
private theorem box11439_14_gram40_run0_eq : (box11439_14_gram39_left.bind (run row11439Orientation.signs 11 0xa052a27121303270a1837083815093a887a385a3a753)) = box11439_14_gram40_run0 := by decide +kernel

private theorem box11439_14_gram40_run : box11439_14_gram39_left.bind (run row11439Orientation.signs 11 0xa052a27121303270a1837083815093a887a385a3a753) = box11439_14_gram40_run0 :=
  box11439_14_gram40_run0_eq

private def box11439_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram40_run0 0 0 3 5 (-93302386778635) false).map Grid.toRows)
private def box11439_14_gram40_left : Option (Grid 12) := box11439_14_gram40_leftRows.map Grid.ofRows
private theorem box11439_14_gram40_left_eq : splitChild? row11439Orientation.signs box11439_14_gram40_run0 0 0 3 5 (-93302386778635) false = box11439_14_gram40_left := by decide +kernel

private def box11439_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram40_run0 0 0 3 5 (-93302386778635) true).map Grid.toRows)
private def box11439_14_gram40_right : Option (Grid 12) := box11439_14_gram40_rightRows.map Grid.ofRows
private theorem box11439_14_gram40_right_eq : splitChild? row11439Orientation.signs box11439_14_gram40_run0 0 0 3 5 (-93302386778635) true = box11439_14_gram40_right := by decide +kernel

private def box11439_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram40_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530))).map Grid.toRows)
private def box11439_14_gram41_run0 : Option (Grid 12) := box11439_14_gram41_run0Rows.map Grid.ofRows
private theorem box11439_14_gram41_run0_eq : (box11439_14_gram40_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530)) = box11439_14_gram41_run0 := by decide +kernel

private theorem box11439_14_gram41_run : box11439_14_gram40_left.bind (run row11439Orientation.signs 6 0x50a8a085a083a07380538530) = box11439_14_gram41_run0 :=
  box11439_14_gram41_run0_eq

def box11439_14_gram41 : Tree 12 := .close 6 0x50a8a085a083a07380538530
private theorem box11439_14_gram41_checked : box11439_14_gram41.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram41_run (by decide +kernel)

private def box11439_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram40_right.bind (run row11439Orientation.signs 22 0x72a521536572637240a1a27172a5a1835183a073a052a27182308130213080533270815085a37083a7538753))).map Grid.toRows)
private def box11439_14_gram42_run0 : Option (Grid 12) := box11439_14_gram42_run0Rows.map Grid.ofRows
private theorem box11439_14_gram42_run0_eq : (box11439_14_gram40_right.bind (run row11439Orientation.signs 22 0x72a521536572637240a1a27172a5a1835183a073a052a27182308130213080533270815085a37083a7538753)) = box11439_14_gram42_run0 := by decide +kernel

private theorem box11439_14_gram42_run : box11439_14_gram40_right.bind (run row11439Orientation.signs 22 0x72a521536572637240a1a27172a5a1835183a073a052a27182308130213080533270815085a37083a7538753) = box11439_14_gram42_run0 :=
  box11439_14_gram42_run0_eq

private def box11439_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram42_run0 0 0 0 5 (92424914180648) false).map Grid.toRows)
private def box11439_14_gram42_left : Option (Grid 12) := box11439_14_gram42_leftRows.map Grid.ofRows
private theorem box11439_14_gram42_left_eq : splitChild? row11439Orientation.signs box11439_14_gram42_run0 0 0 0 5 (92424914180648) false = box11439_14_gram42_left := by decide +kernel

private def box11439_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram42_run0 0 0 0 5 (92424914180648) true).map Grid.toRows)
private def box11439_14_gram42_right : Option (Grid 12) := box11439_14_gram42_rightRows.map Grid.ofRows
private theorem box11439_14_gram42_right_eq : splitChild? row11439Orientation.signs box11439_14_gram42_run0 0 0 0 5 (92424914180648) true = box11439_14_gram42_right := by decide +kernel

private def box11439_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram42_left.bind (run row11439Orientation.signs 32 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a0837083807387537453a15274327032a271432185a092804250a150215021305120a710321090547132703240a18231402151a021303210a05380536452a0524250215021303210))).map Grid.toRows)
private def box11439_14_gram43_run0 : Option (Grid 12) := box11439_14_gram43_run0Rows.map Grid.ofRows
private theorem box11439_14_gram43_run0_eq : (box11439_14_gram42_left.bind (run row11439Orientation.signs 32 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a0837083807387537453a15274327032a271432185a092804250a150215021305120a710321090547132703240a18231402151a021303210a05380536452a0524250215021303210)) = box11439_14_gram43_run0 := by decide +kernel

private def box11439_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram43_run0.bind (run row11439Orientation.signs 32 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a083708380738753))).map Grid.toRows)
private def box11439_14_gram43_run32 : Option (Grid 12) := box11439_14_gram43_run32Rows.map Grid.ofRows
private theorem box11439_14_gram43_run32_eq : (box11439_14_gram43_run0.bind (run row11439Orientation.signs 32 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a083708380738753)) = box11439_14_gram43_run32 := by decide +kernel

private def box11439_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram43_run32.bind (run row11439Orientation.signs 32 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a0))).map Grid.toRows)
private def box11439_14_gram43_run64 : Option (Grid 12) := box11439_14_gram43_run64Rows.map Grid.ofRows
private theorem box11439_14_gram43_run64_eq : (box11439_14_gram43_run32.bind (run row11439Orientation.signs 32 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a0)) = box11439_14_gram43_run64 := by decide +kernel

private def box11439_14_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram43_run64.bind (run row11439Orientation.signs 5 0x4396938563a463949643))).map Grid.toRows)
private def box11439_14_gram43_run96 : Option (Grid 12) := box11439_14_gram43_run96Rows.map Grid.ofRows
private theorem box11439_14_gram43_run96_eq : (box11439_14_gram43_run64.bind (run row11439Orientation.signs 5 0x4396938563a463949643)) = box11439_14_gram43_run96 := by decide +kernel

private theorem box11439_14_gram43_run : box11439_14_gram42_left.bind (run row11439Orientation.signs 101 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a0837083807387537453a15274327032a271432185a092804250a150215021305120a710321090547132703240a18231402151a021303210a05380536452a0524250215021303210) = box11439_14_gram43_run96 :=
  run_from_eq row11439Orientation.signs 32 69 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a0837083807387537453a15274327032a271432185a092804250a150215021305120a710321090547132703240a18231402151a021303210a05380536452a0524250215021303210 box11439_14_gram43_run0_eq (run_from_eq row11439Orientation.signs 32 37 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a083708380738753 box11439_14_gram43_run32_eq (run_from_eq row11439Orientation.signs 32 5 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a0 box11439_14_gram43_run64_eq (box11439_14_gram43_run96_eq)))

def box11439_14_gram43 : Tree 12 := .close 101 0x4396938563a46394964395439382937295328532643242a18231432185a02130321063a882a6a47586a463a421a4807387539243a04374326432703242a140a1a2414321402185a084a02130a7104210321072a5a47563a4807387537453a0436372a1526432703240a1a2714321402185a0713021305120a710321072a5a47563a4a0837083807387537453a15274327032a271432185a092804250a150215021305120a710321090547132703240a18231402151a021303210a05380536452a0524250215021303210
private theorem box11439_14_gram43_checked : box11439_14_gram43.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram42_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram43_run (by decide +kernel)

private def box11439_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram42_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530))).map Grid.toRows)
private def box11439_14_gram44_run0 : Option (Grid 12) := box11439_14_gram44_run0Rows.map Grid.ofRows
private theorem box11439_14_gram44_run0_eq : (box11439_14_gram42_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530)) = box11439_14_gram44_run0 := by decide +kernel

private theorem box11439_14_gram44_run : box11439_14_gram42_right.bind (run row11439Orientation.signs 5 0xa085a0838053a0528530) = box11439_14_gram44_run0 :=
  box11439_14_gram44_run0_eq

def box11439_14_gram44 : Tree 12 := .close 5 0xa085a0838053a0528530
private theorem box11439_14_gram44_checked : box11439_14_gram44.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram42_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram44_run (by decide +kernel)

def box11439_14_gram42 : Tree 12 := .split 22 0x72a521536572637240a1a27172a5a1835183a073a052a27182308130213080533270815085a37083a7538753 0 5 (92424914180648) box11439_14_gram43 box11439_14_gram44
private theorem box11439_14_gram42_checked : box11439_14_gram42.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram42_run box11439_14_gram42_left_eq box11439_14_gram42_right_eq box11439_14_gram43_checked box11439_14_gram44_checked

def box11439_14_gram40 : Tree 12 := .split 11 0xa052a27121303270a1837083815093a887a385a3a753 3 5 (-93302386778635) box11439_14_gram41 box11439_14_gram42
private theorem box11439_14_gram40_checked : box11439_14_gram40.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram40_run box11439_14_gram40_left_eq box11439_14_gram40_right_eq box11439_14_gram41_checked box11439_14_gram42_checked

private def box11439_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram39_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753))).map Grid.toRows)
private def box11439_14_gram45_run0 : Option (Grid 12) := box11439_14_gram45_run0Rows.map Grid.ofRows
private theorem box11439_14_gram45_run0_eq : (box11439_14_gram39_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753)) = box11439_14_gram45_run0 := by decide +kernel

private theorem box11439_14_gram45_run : box11439_14_gram39_right.bind (run row11439Orientation.signs 8 0x21303270a1837083815087a385a3a753) = box11439_14_gram45_run0 :=
  box11439_14_gram45_run0_eq

private def box11439_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram45_run0 0 0 3 5 (-93302386778635) false).map Grid.toRows)
private def box11439_14_gram45_left : Option (Grid 12) := box11439_14_gram45_leftRows.map Grid.ofRows
private theorem box11439_14_gram45_left_eq : splitChild? row11439Orientation.signs box11439_14_gram45_run0 0 0 3 5 (-93302386778635) false = box11439_14_gram45_left := by decide +kernel

private def box11439_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram45_run0 0 0 3 5 (-93302386778635) true).map Grid.toRows)
private def box11439_14_gram45_right : Option (Grid 12) := box11439_14_gram45_rightRows.map Grid.ofRows
private theorem box11439_14_gram45_right_eq : splitChild? row11439Orientation.signs box11439_14_gram45_run0 0 0 3 5 (-93302386778635) true = box11439_14_gram45_right := by decide +kernel

private def box11439_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram45_left.bind (run row11439Orientation.signs 27 0x71a2a17272a1a271a721a1507230713051302130321021a7a085a27585a3a183a08370835083a0738073a75387537053815085305130))).map Grid.toRows)
private def box11439_14_gram46_run0 : Option (Grid 12) := box11439_14_gram46_run0Rows.map Grid.ofRows
private theorem box11439_14_gram46_run0_eq : (box11439_14_gram45_left.bind (run row11439Orientation.signs 27 0x71a2a17272a1a271a721a1507230713051302130321021a7a085a27585a3a183a08370835083a0738073a75387537053815085305130)) = box11439_14_gram46_run0 := by decide +kernel

private theorem box11439_14_gram46_run : box11439_14_gram45_left.bind (run row11439Orientation.signs 27 0x71a2a17272a1a271a721a1507230713051302130321021a7a085a27585a3a183a08370835083a0738073a75387537053815085305130) = box11439_14_gram46_run0 :=
  box11439_14_gram46_run0_eq

def box11439_14_gram46 : Tree 12 := .close 27 0x71a2a17272a1a271a721a1507230713051302130321021a7a085a27585a3a183a08370835083a0738073a75387537053815085305130
private theorem box11439_14_gram46_checked : box11439_14_gram46.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram46_run (by decide +kernel)

private def box11439_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram45_right.bind (run row11439Orientation.signs 32 0x71a272a1a271a170723071302130a710321021a732a570a5a183a073a052a271817070a5a1837083a07380738753a052a271815085a370838073a75387537053))).map Grid.toRows)
private def box11439_14_gram47_run0 : Option (Grid 12) := box11439_14_gram47_run0Rows.map Grid.ofRows
private theorem box11439_14_gram47_run0_eq : (box11439_14_gram45_right.bind (run row11439Orientation.signs 32 0x71a272a1a271a170723071302130a710321021a732a570a5a183a073a052a271817070a5a1837083a07380738753a052a271815085a370838073a75387537053)) = box11439_14_gram47_run0 := by decide +kernel

private theorem box11439_14_gram47_run : box11439_14_gram45_right.bind (run row11439Orientation.signs 32 0x71a272a1a271a170723071302130a710321021a732a570a5a183a073a052a271817070a5a1837083a07380738753a052a271815085a370838073a75387537053) = box11439_14_gram47_run0 :=
  box11439_14_gram47_run0_eq

def box11439_14_gram47 : Tree 12 := .close 32 0x71a272a1a271a170723071302130a710321021a732a570a5a183a073a052a271817070a5a1837083a07380738753a052a271815085a370838073a75387537053
private theorem box11439_14_gram47_checked : box11439_14_gram47.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram47_run (by decide +kernel)

def box11439_14_gram45 : Tree 12 := .split 8 0x21303270a1837083815087a385a3a753 3 5 (-93302386778635) box11439_14_gram46 box11439_14_gram47
private theorem box11439_14_gram45_checked : box11439_14_gram45.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram45_run box11439_14_gram45_left_eq box11439_14_gram45_right_eq box11439_14_gram46_checked box11439_14_gram47_checked

def box11439_14_gram39 : Tree 12 := .split 2 0x70535130 3 10 (-141622774436083) box11439_14_gram40 box11439_14_gram45
private theorem box11439_14_gram39_checked : box11439_14_gram39.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram39_run box11439_14_gram39_left_eq box11439_14_gram39_right_eq box11439_14_gram40_checked box11439_14_gram45_checked

def box11439_14_gram35 : Tree 12 := .split 3 0x85a3a7534253 0 5 (71334599095632) box11439_14_gram36 box11439_14_gram39
private theorem box11439_14_gram35_checked : box11439_14_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram35_run box11439_14_gram35_left_eq box11439_14_gram35_right_eq box11439_14_gram36_checked box11439_14_gram39_checked

private theorem box11439_14_gram48_run : box11439_14_gram34_right.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram34_right :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram34_right

private def box11439_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram34_right 0 0 0 5 (71334599095632) false).map Grid.toRows)
private def box11439_14_gram48_left : Option (Grid 12) := box11439_14_gram48_leftRows.map Grid.ofRows
private theorem box11439_14_gram48_left_eq : splitChild? row11439Orientation.signs box11439_14_gram34_right 0 0 0 5 (71334599095632) false = box11439_14_gram48_left := by decide +kernel

private def box11439_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram34_right 0 0 0 5 (71334599095632) true).map Grid.toRows)
private def box11439_14_gram48_right : Option (Grid 12) := box11439_14_gram48_rightRows.map Grid.ofRows
private theorem box11439_14_gram48_right_eq : splitChild? row11439Orientation.signs box11439_14_gram34_right 0 0 0 5 (71334599095632) true = box11439_14_gram48_right := by decide +kernel

private def box11439_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram48_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_14_gram49_run0 : Option (Grid 12) := box11439_14_gram49_run0Rows.map Grid.ofRows
private theorem box11439_14_gram49_run0_eq : (box11439_14_gram48_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_14_gram49_run0 := by decide +kernel

private theorem box11439_14_gram49_run : box11439_14_gram48_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_14_gram49_run0 :=
  box11439_14_gram49_run0_eq

def box11439_14_gram49 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_14_gram49_checked : box11439_14_gram49.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram49_run (by decide +kernel)

private theorem box11439_14_gram50_run : box11439_14_gram48_right.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram48_right :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram48_right

private def box11439_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram48_right 0 0 3 10 (-141622774436083) false).map Grid.toRows)
private def box11439_14_gram50_left : Option (Grid 12) := box11439_14_gram50_leftRows.map Grid.ofRows
private theorem box11439_14_gram50_left_eq : splitChild? row11439Orientation.signs box11439_14_gram48_right 0 0 3 10 (-141622774436083) false = box11439_14_gram50_left := by decide +kernel

private def box11439_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram48_right 0 0 3 10 (-141622774436083) true).map Grid.toRows)
private def box11439_14_gram50_right : Option (Grid 12) := box11439_14_gram50_rightRows.map Grid.ofRows
private theorem box11439_14_gram50_right_eq : splitChild? row11439Orientation.signs box11439_14_gram48_right 0 0 3 10 (-141622774436083) true = box11439_14_gram50_right := by decide +kernel

private def box11439_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram50_left.bind (run row11439Orientation.signs 5 0xa05293a8a27676a5a753))).map Grid.toRows)
private def box11439_14_gram51_run0 : Option (Grid 12) := box11439_14_gram51_run0Rows.map Grid.ofRows
private theorem box11439_14_gram51_run0_eq : (box11439_14_gram50_left.bind (run row11439Orientation.signs 5 0xa05293a8a27676a5a753)) = box11439_14_gram51_run0 := by decide +kernel

private theorem box11439_14_gram51_run : box11439_14_gram50_left.bind (run row11439Orientation.signs 5 0xa05293a8a27676a5a753) = box11439_14_gram51_run0 :=
  box11439_14_gram51_run0_eq

private def box11439_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram51_run0 0 0 3 5 (-50286370432019) false).map Grid.toRows)
private def box11439_14_gram51_left : Option (Grid 12) := box11439_14_gram51_leftRows.map Grid.ofRows
private theorem box11439_14_gram51_left_eq : splitChild? row11439Orientation.signs box11439_14_gram51_run0 0 0 3 5 (-50286370432019) false = box11439_14_gram51_left := by decide +kernel

private def box11439_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram51_run0 0 0 3 5 (-50286370432019) true).map Grid.toRows)
private def box11439_14_gram51_right : Option (Grid 12) := box11439_14_gram51_rightRows.map Grid.ofRows
private theorem box11439_14_gram51_right_eq : splitChild? row11439Orientation.signs box11439_14_gram51_run0 0 0 3 5 (-50286370432019) true = box11439_14_gram51_right := by decide +kernel

private def box11439_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram51_left.bind (run row11439Orientation.signs 32 0x63a565a2a25321503210a183518381722150213032105183a07381722150213032105183825381722130321021505183825381722130321082538230213032102150213051833270817070838073875385a342537053))).map Grid.toRows)
private def box11439_14_gram52_run0 : Option (Grid 12) := box11439_14_gram52_run0Rows.map Grid.ofRows
private theorem box11439_14_gram52_run0_eq : (box11439_14_gram51_left.bind (run row11439Orientation.signs 32 0x63a565a2a25321503210a183518381722150213032105183a07381722150213032105183825381722130321021505183825381722130321082538230213032102150213051833270817070838073875385a342537053)) = box11439_14_gram52_run0 := by decide +kernel

private def box11439_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram52_run0.bind (run row11439Orientation.signs 11 0x63a565a2a25321503210a18351838172215021303210))).map Grid.toRows)
private def box11439_14_gram52_run32 : Option (Grid 12) := box11439_14_gram52_run32Rows.map Grid.ofRows
private theorem box11439_14_gram52_run32_eq : (box11439_14_gram52_run0.bind (run row11439Orientation.signs 11 0x63a565a2a25321503210a18351838172215021303210)) = box11439_14_gram52_run32 := by decide +kernel

private theorem box11439_14_gram52_run : box11439_14_gram51_left.bind (run row11439Orientation.signs 43 0x63a565a2a25321503210a183518381722150213032105183a07381722150213032105183825381722130321021505183825381722130321082538230213032102150213051833270817070838073875385a342537053) = box11439_14_gram52_run32 :=
  run_from_eq row11439Orientation.signs 32 11 0x63a565a2a25321503210a183518381722150213032105183a07381722150213032105183825381722130321021505183825381722130321082538230213032102150213051833270817070838073875385a342537053 box11439_14_gram52_run0_eq (box11439_14_gram52_run32_eq)

private def box11439_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram52_run32 0 0 0 5 (92612717514093) false).map Grid.toRows)
private def box11439_14_gram52_left : Option (Grid 12) := box11439_14_gram52_leftRows.map Grid.ofRows
private theorem box11439_14_gram52_left_eq : splitChild? row11439Orientation.signs box11439_14_gram52_run32 0 0 0 5 (92612717514093) false = box11439_14_gram52_left := by decide +kernel

private def box11439_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram52_run32 0 0 0 5 (92612717514093) true).map Grid.toRows)
private def box11439_14_gram52_right : Option (Grid 12) := box11439_14_gram52_rightRows.map Grid.ofRows
private theorem box11439_14_gram52_right_eq : splitChild? row11439Orientation.signs box11439_14_gram52_run32 0 0 0 5 (92612717514093) true = box11439_14_gram52_right := by decide +kernel

private def box11439_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram52_left.bind (run row11439Orientation.signs 32 0x52a121502130512032105183a253a15285a02150213053205120321051838073a253703285a021303210a1838073a053a0527032325081502150513021303210))).map Grid.toRows)
private def box11439_14_gram53_run0 : Option (Grid 12) := box11439_14_gram53_run0Rows.map Grid.ofRows
private theorem box11439_14_gram53_run0_eq : (box11439_14_gram52_left.bind (run row11439Orientation.signs 32 0x52a121502130512032105183a253a15285a02150213053205120321051838073a253703285a021303210a1838073a053a0527032325081502150513021303210)) = box11439_14_gram53_run0 := by decide +kernel

private theorem box11439_14_gram53_run : box11439_14_gram52_left.bind (run row11439Orientation.signs 32 0x52a121502130512032105183a253a15285a02150213053205120321051838073a253703285a021303210a1838073a053a0527032325081502150513021303210) = box11439_14_gram53_run0 :=
  box11439_14_gram53_run0_eq

def box11439_14_gram53 : Tree 12 := .close 32 0x52a121502130512032105183a253a15285a02150213053205120321051838073a253703285a021303210a1838073a053a0527032325081502150513021303210
private theorem box11439_14_gram53_checked : box11439_14_gram53.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram53_run (by decide +kernel)

private def box11439_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram52_right.bind (run row11439Orientation.signs 32 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a48653653264326032432142502130321063a4a053a043643240a14321425021502130321063a5a1835183a0838053705340536452a052653240a142503250815021505130))).map Grid.toRows)
private def box11439_14_gram54_run0 : Option (Grid 12) := box11439_14_gram54_run0Rows.map Grid.ofRows
private theorem box11439_14_gram54_run0_eq : (box11439_14_gram52_right.bind (run row11439Orientation.signs 32 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a48653653264326032432142502130321063a4a053a043643240a14321425021502130321063a5a1835183a0838053705340536452a052653240a142503250815021505130)) = box11439_14_gram54_run0 := by decide +kernel

private def box11439_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram54_run0.bind (run row11439Orientation.signs 32 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a486536532))).map Grid.toRows)
private def box11439_14_gram54_run32 : Option (Grid 12) := box11439_14_gram54_run32Rows.map Grid.ofRows
private theorem box11439_14_gram54_run32_eq : (box11439_14_gram54_run0.bind (run row11439Orientation.signs 32 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a486536532)) = box11439_14_gram54_run32 := by decide +kernel

private def box11439_14_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram54_run32.bind (run row11439Orientation.signs 25 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250))).map Grid.toRows)
private def box11439_14_gram54_run64 : Option (Grid 12) := box11439_14_gram54_run64Rows.map Grid.ofRows
private theorem box11439_14_gram54_run64_eq : (box11439_14_gram54_run32.bind (run row11439Orientation.signs 25 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250)) = box11439_14_gram54_run64 := by decide +kernel

private theorem box11439_14_gram54_run : box11439_14_gram52_right.bind (run row11439Orientation.signs 89 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a48653653264326032432142502130321063a4a053a043643240a14321425021502130321063a5a1835183a0838053705340536452a052653240a142503250815021505130) = box11439_14_gram54_run64 :=
  run_from_eq row11439Orientation.signs 32 57 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a48653653264326032432142502130321063a4a053a043643240a14321425021502130321063a5a1835183a0838053705340536452a052653240a142503250815021505130 box11439_14_gram54_run0_eq (run_from_eq row11439Orientation.signs 32 25 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a486536532 box11439_14_gram54_run32_eq (box11439_14_gram54_run64_eq))

private def box11439_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram54_run64 0 0 3 10 (-152907215653820) false).map Grid.toRows)
private def box11439_14_gram54_left : Option (Grid 12) := box11439_14_gram54_leftRows.map Grid.ofRows
private theorem box11439_14_gram54_left_eq : splitChild? row11439Orientation.signs box11439_14_gram54_run64 0 0 3 10 (-152907215653820) false = box11439_14_gram54_left := by decide +kernel

private def box11439_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram54_run64 0 0 3 10 (-152907215653820) true).map Grid.toRows)
private def box11439_14_gram54_right : Option (Grid 12) := box11439_14_gram54_rightRows.map Grid.ofRows
private theorem box11439_14_gram54_right_eq : splitChild? row11439Orientation.signs box11439_14_gram54_run64 0 0 3 10 (-152907215653820) true = box11439_14_gram54_right := by decide +kernel

private def box11439_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram54_left.bind (run row11439Orientation.signs 32 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250425021502130321060a882a65183a08380526052613276a140a1924186a065a0215093a863a882a685a364a361a3a1835183a083a7536152605286a085a065a0))).map Grid.toRows)
private def box11439_14_gram55_run0 : Option (Grid 12) := box11439_14_gram55_run0Rows.map Grid.ofRows
private theorem box11439_14_gram55_run0_eq : (box11439_14_gram54_left.bind (run row11439Orientation.signs 32 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250425021502130321060a882a65183a08380526052613276a140a1924186a065a0215093a863a882a685a364a361a3a1835183a083a7536152605286a085a065a0)) = box11439_14_gram55_run0 := by decide +kernel

private def box11439_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram55_run0.bind (run row11439Orientation.signs 32 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250))).map Grid.toRows)
private def box11439_14_gram55_run32 : Option (Grid 12) := box11439_14_gram55_run32Rows.map Grid.ofRows
private theorem box11439_14_gram55_run32_eq : (box11439_14_gram55_run0.bind (run row11439Orientation.signs 32 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250)) = box11439_14_gram55_run32 := by decide +kernel

private def box11439_14_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram55_run32.bind (run row11439Orientation.signs 22 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a082504250))).map Grid.toRows)
private def box11439_14_gram55_run64 : Option (Grid 12) := box11439_14_gram55_run64Rows.map Grid.ofRows
private theorem box11439_14_gram55_run64_eq : (box11439_14_gram55_run32.bind (run row11439Orientation.signs 22 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a082504250)) = box11439_14_gram55_run64 := by decide +kernel

private theorem box11439_14_gram55_run : box11439_14_gram54_left.bind (run row11439Orientation.signs 86 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250425021502130321060a882a65183a08380526052613276a140a1924186a065a0215093a863a882a685a364a361a3a1835183a083a7536152605286a085a065a0) = box11439_14_gram55_run64 :=
  run_from_eq row11439Orientation.signs 32 54 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250425021502130321060a882a65183a08380526052613276a140a1924186a065a0215093a863a882a685a364a361a3a1835183a083a7536152605286a085a065a0 box11439_14_gram55_run0_eq (run_from_eq row11439Orientation.signs 32 22 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250 box11439_14_gram55_run32_eq (box11439_14_gram55_run64_eq))

def box11439_14_gram55 : Tree 12 := .close 86 0x9543958282312180539882a6439693859285936464932183926396439543938264328132432186a08250425021308520321063a892b682a6b2762183a0839243958293825082805276a140a1432186a02130321092b682a6b276a083a453924380526052432186a065a08250425021502130321060a882a65183a08380526052613276a140a1924186a065a0215093a863a882a685a364a361a3a1835183a083a7536152605286a085a065a0
private theorem box11439_14_gram55_checked : box11439_14_gram55.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram55_run (by decide +kernel)

private def box11439_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram54_right.bind (run row11439Orientation.signs 32 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a19241432186a065a061a051a04250a1502150a1306520a71063a860a882a6a1837183a0838753a453615280526052653240a186a085a065a051a0a150a1308130))).map Grid.toRows)
private def box11439_14_gram56_run0 : Option (Grid 12) := box11439_14_gram56_run0Rows.map Grid.ofRows
private theorem box11439_14_gram56_run0_eq : (box11439_14_gram54_right.bind (run row11439Orientation.signs 32 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a19241432186a065a061a051a04250a1502150a1306520a71063a860a882a6a1837183a0838753a453615280526052653240a186a085a065a051a0a150a1308130)) = box11439_14_gram56_run0 := by decide +kernel

private def box11439_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram56_run0.bind (run row11439Orientation.signs 32 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a1))).map Grid.toRows)
private def box11439_14_gram56_run32 : Option (Grid 12) := box11439_14_gram56_run32Rows.map Grid.ofRows
private theorem box11439_14_gram56_run32_eq : (box11439_14_gram56_run0.bind (run row11439Orientation.signs 32 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a1)) = box11439_14_gram56_run32 := by decide +kernel

private def box11439_14_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram56_run32.bind (run row11439Orientation.signs 1 0x9385))).map Grid.toRows)
private def box11439_14_gram56_run64 : Option (Grid 12) := box11439_14_gram56_run64Rows.map Grid.ofRows
private theorem box11439_14_gram56_run64_eq : (box11439_14_gram56_run32.bind (run row11439Orientation.signs 1 0x9385)) = box11439_14_gram56_run64 := by decide +kernel

private theorem box11439_14_gram56_run : box11439_14_gram54_right.bind (run row11439Orientation.signs 65 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a19241432186a065a061a051a04250a1502150a1306520a71063a860a882a6a1837183a0838753a453615280526052653240a186a085a065a051a0a150a1308130) = box11439_14_gram56_run64 :=
  run_from_eq row11439Orientation.signs 32 33 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a19241432186a065a061a051a04250a1502150a1306520a71063a860a882a6a1837183a0838753a453615280526052653240a186a085a065a051a0a150a1308130 box11439_14_gram56_run0_eq (run_from_eq row11439Orientation.signs 32 1 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a1 box11439_14_gram56_run32_eq (box11439_14_gram56_run64_eq))

def box11439_14_gram56 : Tree 12 := .close 65 0x9385936464939643954395829382643263a142a182314321a4502150a130213085206120321060a892b682a621a6b27661a3a083924361528052605276a142a140a19241432186a065a061a051a04250a1502150a1306520a71063a860a882a6a1837183a0838753a453615280526052653240a186a085a065a051a0a150a1308130
private theorem box11439_14_gram56_checked : box11439_14_gram56.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram56_run (by decide +kernel)

def box11439_14_gram54 : Tree 12 := .split 89 0x63a860a882a6a083805286a082a6605286a065a0865060a8914380526052653265a02130321063a860a882a6805286508250213082a66052653265a08650321060526532432165a0605265a02130321063a886536052653265a0213063a860a863a4865365326432321063a863a48653653264326032432142502130321063a4a053a043643240a14321425021502130321063a5a1835183a0838053705340536452a052653240a142503250815021505130 3 10 (-152907215653820) box11439_14_gram55 box11439_14_gram56
private theorem box11439_14_gram54_checked : box11439_14_gram54.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram52_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram54_run box11439_14_gram54_left_eq box11439_14_gram54_right_eq box11439_14_gram55_checked box11439_14_gram56_checked

def box11439_14_gram52 : Tree 12 := .split 43 0x63a565a2a25321503210a183518381722150213032105183a07381722150213032105183825381722130321021505183825381722130321082538230213032102150213051833270817070838073875385a342537053 0 5 (92612717514093) box11439_14_gram53 box11439_14_gram54
private theorem box11439_14_gram52_checked : box11439_14_gram52.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram52_run box11439_14_gram52_left_eq box11439_14_gram52_right_eq box11439_14_gram53_checked box11439_14_gram54_checked

private def box11439_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram51_right.bind (run row11439Orientation.signs 2 0xa076a753))).map Grid.toRows)
private def box11439_14_gram57_run0 : Option (Grid 12) := box11439_14_gram57_run0Rows.map Grid.ofRows
private theorem box11439_14_gram57_run0_eq : (box11439_14_gram51_right.bind (run row11439Orientation.signs 2 0xa076a753)) = box11439_14_gram57_run0 := by decide +kernel

private theorem box11439_14_gram57_run : box11439_14_gram51_right.bind (run row11439Orientation.signs 2 0xa076a753) = box11439_14_gram57_run0 :=
  box11439_14_gram57_run0_eq

def box11439_14_gram57 : Tree 12 := .close 2 0xa076a753
private theorem box11439_14_gram57_checked : box11439_14_gram57.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram57_run (by decide +kernel)

def box11439_14_gram51 : Tree 12 := .split 5 0xa05293a8a27676a5a753 3 5 (-50286370432019) box11439_14_gram52 box11439_14_gram57
private theorem box11439_14_gram51_checked : box11439_14_gram51.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram51_run box11439_14_gram51_left_eq box11439_14_gram51_right_eq box11439_14_gram52_checked box11439_14_gram57_checked

private theorem box11439_14_gram58_run : box11439_14_gram50_right.bind (run row11439Orientation.signs 0 0x0) = box11439_14_gram50_right :=
  run_from_zero row11439Orientation.signs 0 box11439_14_gram50_right

private def box11439_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram50_right 0 0 3 5 (-50286370432019) false).map Grid.toRows)
private def box11439_14_gram58_left : Option (Grid 12) := box11439_14_gram58_leftRows.map Grid.ofRows
private theorem box11439_14_gram58_left_eq : splitChild? row11439Orientation.signs box11439_14_gram50_right 0 0 3 5 (-50286370432019) false = box11439_14_gram58_left := by decide +kernel

private def box11439_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram50_right 0 0 3 5 (-50286370432019) true).map Grid.toRows)
private def box11439_14_gram58_right : Option (Grid 12) := box11439_14_gram58_rightRows.map Grid.ofRows
private theorem box11439_14_gram58_right_eq : splitChild? row11439Orientation.signs box11439_14_gram50_right 0 0 3 5 (-50286370432019) true = box11439_14_gram58_right := by decide +kernel

private def box11439_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram58_left.bind (run row11439Orientation.signs 32 0x21502130321051838172215021303210518382538172215021303210518381728230213032108253213032102130321021502130518332708170708380738753a27676a585a3a75342537053))).map Grid.toRows)
private def box11439_14_gram59_run0 : Option (Grid 12) := box11439_14_gram59_run0Rows.map Grid.ofRows
private theorem box11439_14_gram59_run0_eq : (box11439_14_gram58_left.bind (run row11439Orientation.signs 32 0x21502130321051838172215021303210518382538172215021303210518381728230213032108253213032102130321021502130518332708170708380738753a27676a585a3a75342537053)) = box11439_14_gram59_run0 := by decide +kernel

private def box11439_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram59_run0.bind (run row11439Orientation.signs 6 0x215021303210518381722150))).map Grid.toRows)
private def box11439_14_gram59_run32 : Option (Grid 12) := box11439_14_gram59_run32Rows.map Grid.ofRows
private theorem box11439_14_gram59_run32_eq : (box11439_14_gram59_run0.bind (run row11439Orientation.signs 6 0x215021303210518381722150)) = box11439_14_gram59_run32 := by decide +kernel

private theorem box11439_14_gram59_run : box11439_14_gram58_left.bind (run row11439Orientation.signs 38 0x21502130321051838172215021303210518382538172215021303210518381728230213032108253213032102130321021502130518332708170708380738753a27676a585a3a75342537053) = box11439_14_gram59_run32 :=
  run_from_eq row11439Orientation.signs 32 6 0x21502130321051838172215021303210518382538172215021303210518381728230213032108253213032102130321021502130518332708170708380738753a27676a585a3a75342537053 box11439_14_gram59_run0_eq (box11439_14_gram59_run32_eq)

private def box11439_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram59_run32 0 0 0 5 (92612717514093) false).map Grid.toRows)
private def box11439_14_gram59_left : Option (Grid 12) := box11439_14_gram59_leftRows.map Grid.ofRows
private theorem box11439_14_gram59_left_eq : splitChild? row11439Orientation.signs box11439_14_gram59_run32 0 0 0 5 (92612717514093) false = box11439_14_gram59_left := by decide +kernel

private def box11439_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_14_gram59_run32 0 0 0 5 (92612717514093) true).map Grid.toRows)
private def box11439_14_gram59_right : Option (Grid 12) := box11439_14_gram59_rightRows.map Grid.ofRows
private theorem box11439_14_gram59_right_eq : splitChild? row11439Orientation.signs box11439_14_gram59_run32 0 0 0 5 (92612717514093) true = box11439_14_gram59_right := by decide +kernel

private def box11439_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram59_left.bind (run row11439Orientation.signs 6 0x312032a5a253325021503210))).map Grid.toRows)
private def box11439_14_gram60_run0 : Option (Grid 12) := box11439_14_gram60_run0Rows.map Grid.ofRows
private theorem box11439_14_gram60_run0_eq : (box11439_14_gram59_left.bind (run row11439Orientation.signs 6 0x312032a5a253325021503210)) = box11439_14_gram60_run0 := by decide +kernel

private theorem box11439_14_gram60_run : box11439_14_gram59_left.bind (run row11439Orientation.signs 6 0x312032a5a253325021503210) = box11439_14_gram60_run0 :=
  box11439_14_gram60_run0_eq

def box11439_14_gram60 : Tree 12 := .close 6 0x312032a5a253325021503210
private theorem box11439_14_gram60_checked : box11439_14_gram60.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box11439_14_gram60_run (by decide +kernel)

private def box11439_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram59_right.bind (run row11439Orientation.signs 22 0xa4214250a430a1302130432032a5a05240a1a2714250325021503210a1835183a0734053a052815021505130))).map Grid.toRows)
private def box11439_14_gram61_run0 : Option (Grid 12) := box11439_14_gram61_run0Rows.map Grid.ofRows
private theorem box11439_14_gram61_run0_eq : (box11439_14_gram59_right.bind (run row11439Orientation.signs 22 0xa4214250a430a1302130432032a5a05240a1a2714250325021503210a1835183a0734053a052815021505130)) = box11439_14_gram61_run0 := by decide +kernel

private theorem box11439_14_gram61_run : box11439_14_gram59_right.bind (run row11439Orientation.signs 22 0xa4214250a430a1302130432032a5a05240a1a2714250325021503210a1835183a0734053a052815021505130) = box11439_14_gram61_run0 :=
  box11439_14_gram61_run0_eq

def box11439_14_gram61 : Tree 12 := .close 22 0xa4214250a430a1302130432032a5a05240a1a2714250325021503210a1835183a0734053a052815021505130
private theorem box11439_14_gram61_checked : box11439_14_gram61.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram59_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram61_run (by decide +kernel)

def box11439_14_gram59 : Tree 12 := .split 38 0x21502130321051838172215021303210518382538172215021303210518381728230213032108253213032102130321021502130518332708170708380738753a27676a585a3a75342537053 0 5 (92612717514093) box11439_14_gram60 box11439_14_gram61
private theorem box11439_14_gram59_checked : box11439_14_gram59.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box11439_14_gram59_run box11439_14_gram59_left_eq box11439_14_gram59_right_eq box11439_14_gram60_checked box11439_14_gram61_checked

private def box11439_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_14_gram58_right.bind (run row11439Orientation.signs 12 0x5320321050212130321032a521303210a276a75321505130))).map Grid.toRows)
private def box11439_14_gram62_run0 : Option (Grid 12) := box11439_14_gram62_run0Rows.map Grid.ofRows
private theorem box11439_14_gram62_run0_eq : (box11439_14_gram58_right.bind (run row11439Orientation.signs 12 0x5320321050212130321032a521303210a276a75321505130)) = box11439_14_gram62_run0 := by decide +kernel

private theorem box11439_14_gram62_run : box11439_14_gram58_right.bind (run row11439Orientation.signs 12 0x5320321050212130321032a521303210a276a75321505130) = box11439_14_gram62_run0 :=
  box11439_14_gram62_run0_eq

def box11439_14_gram62 : Tree 12 := .close 12 0x5320321050212130321032a521303210a276a75321505130
private theorem box11439_14_gram62_checked : box11439_14_gram62.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box11439_14_gram62_run (by decide +kernel)

def box11439_14_gram58 : Tree 12 := .split 0 0x0 3 5 (-50286370432019) box11439_14_gram59 box11439_14_gram62
private theorem box11439_14_gram58_checked : box11439_14_gram58.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram58_run box11439_14_gram58_left_eq box11439_14_gram58_right_eq box11439_14_gram59_checked box11439_14_gram62_checked

def box11439_14_gram50 : Tree 12 := .split 0 0x0 3 10 (-141622774436083) box11439_14_gram51 box11439_14_gram58
private theorem box11439_14_gram50_checked : box11439_14_gram50.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram50_run box11439_14_gram50_left_eq box11439_14_gram50_right_eq box11439_14_gram51_checked box11439_14_gram58_checked

def box11439_14_gram48 : Tree 12 := .split 0 0x0 0 5 (71334599095632) box11439_14_gram49 box11439_14_gram50
private theorem box11439_14_gram48_checked : box11439_14_gram48.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram48_run box11439_14_gram48_left_eq box11439_14_gram48_right_eq box11439_14_gram49_checked box11439_14_gram50_checked

def box11439_14_gram34 : Tree 12 := .split 0 0x0 3 5 (-71794378605327) box11439_14_gram35 box11439_14_gram48
theorem box11439_14_gram34_checked : box11439_14_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box11439_14_gram34_run box11439_14_gram34_left_eq box11439_14_gram34_right_eq box11439_14_gram35_checked box11439_14_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
