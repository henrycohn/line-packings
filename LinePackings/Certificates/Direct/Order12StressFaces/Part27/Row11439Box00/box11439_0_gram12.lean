module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Box00.Bounds

/-! # Gram checks for row 11439 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11439_0_gram12_run : box11439_0_gram2_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram2_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram2_right

private def box11439_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram2_right 0 0 0 5 (61246738316794) false).map Grid.toRows)
private def box11439_0_gram12_left : Option (Grid 12) := box11439_0_gram12_leftRows.map Grid.ofRows
private theorem box11439_0_gram12_left_eq : splitChild? row11439Orientation.signs box11439_0_gram2_right 0 0 0 5 (61246738316794) false = box11439_0_gram12_left := by decide +kernel

private def box11439_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram2_right 0 0 0 5 (61246738316794) true).map Grid.toRows)
private def box11439_0_gram12_right : Option (Grid 12) := box11439_0_gram12_rightRows.map Grid.ofRows
private theorem box11439_0_gram12_right_eq : splitChild? row11439Orientation.signs box11439_0_gram2_right 0 0 0 5 (61246738316794) true = box11439_0_gram12_right := by decide +kernel

private def box11439_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram12_left.bind (run row11439Orientation.signs 14 0x50315130512050737053703270212130532032102130321021505130))).map Grid.toRows)
private def box11439_0_gram13_run0 : Option (Grid 12) := box11439_0_gram13_run0Rows.map Grid.ofRows
private theorem box11439_0_gram13_run0_eq : (box11439_0_gram12_left.bind (run row11439Orientation.signs 14 0x50315130512050737053703270212130532032102130321021505130)) = box11439_0_gram13_run0 := by decide +kernel

private theorem box11439_0_gram13_run : box11439_0_gram12_left.bind (run row11439Orientation.signs 14 0x50315130512050737053703270212130532032102130321021505130) = box11439_0_gram13_run0 :=
  box11439_0_gram13_run0_eq

def box11439_0_gram13 : Tree 12 := .close 14 0x50315130512050737053703270212130532032102130321021505130
private theorem box11439_0_gram13_checked : box11439_0_gram13.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram13_run (by decide +kernel)

private theorem box11439_0_gram14_run : box11439_0_gram12_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram12_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram12_right

private def box11439_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram12_right 0 0 3 10 (-156520458802562) false).map Grid.toRows)
private def box11439_0_gram14_left : Option (Grid 12) := box11439_0_gram14_leftRows.map Grid.ofRows
private theorem box11439_0_gram14_left_eq : splitChild? row11439Orientation.signs box11439_0_gram12_right 0 0 3 10 (-156520458802562) false = box11439_0_gram14_left := by decide +kernel

private def box11439_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram12_right 0 0 3 10 (-156520458802562) true).map Grid.toRows)
private def box11439_0_gram14_right : Option (Grid 12) := box11439_0_gram14_rightRows.map Grid.ofRows
private theorem box11439_0_gram14_right_eq : splitChild? row11439Orientation.signs box11439_0_gram12_right 0 0 3 10 (-156520458802562) true = box11439_0_gram14_right := by decide +kernel

private def box11439_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753))).map Grid.toRows)
private def box11439_0_gram15_run0 : Option (Grid 12) := box11439_0_gram15_run0Rows.map Grid.ofRows
private theorem box11439_0_gram15_run0_eq : (box11439_0_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753)) = box11439_0_gram15_run0 := by decide +kernel

private theorem box11439_0_gram15_run : box11439_0_gram14_left.bind (run row11439Orientation.signs 5 0x6072708393a887a3a753) = box11439_0_gram15_run0 :=
  box11439_0_gram15_run0_eq

private def box11439_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram15_run0 0 0 3 5 (-58990231335756) false).map Grid.toRows)
private def box11439_0_gram15_left : Option (Grid 12) := box11439_0_gram15_leftRows.map Grid.ofRows
private theorem box11439_0_gram15_left_eq : splitChild? row11439Orientation.signs box11439_0_gram15_run0 0 0 3 5 (-58990231335756) false = box11439_0_gram15_left := by decide +kernel

private def box11439_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram15_run0 0 0 3 5 (-58990231335756) true).map Grid.toRows)
private def box11439_0_gram15_right : Option (Grid 12) := box11439_0_gram15_rightRows.map Grid.ofRows
private theorem box11439_0_gram15_right_eq : splitChild? row11439Orientation.signs box11439_0_gram15_run0 0 0 3 5 (-58990231335756) true = box11439_0_gram15_right := by decide +kernel

private def box11439_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253))).map Grid.toRows)
private def box11439_0_gram16_run0 : Option (Grid 12) := box11439_0_gram16_run0Rows.map Grid.ofRows
private theorem box11439_0_gram16_run0_eq : (box11439_0_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253)) = box11439_0_gram16_run0 := by decide +kernel

private theorem box11439_0_gram16_run : box11439_0_gram15_left.bind (run row11439Orientation.signs 2 0x85a34253) = box11439_0_gram16_run0 :=
  box11439_0_gram16_run0_eq

private def box11439_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram16_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11439_0_gram16_left : Option (Grid 12) := box11439_0_gram16_leftRows.map Grid.ofRows
private theorem box11439_0_gram16_left_eq : splitChild? row11439Orientation.signs box11439_0_gram16_run0 0 0 0 5 (85065168438236) false = box11439_0_gram16_left := by decide +kernel

private def box11439_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram16_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11439_0_gram16_right : Option (Grid 12) := box11439_0_gram16_rightRows.map Grid.ofRows
private theorem box11439_0_gram16_right_eq : splitChild? row11439Orientation.signs box11439_0_gram16_run0 0 0 0 5 (85065168438236) true = box11439_0_gram16_right := by decide +kernel

private def box11439_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram16_left.bind (run row11439Orientation.signs 32 0xa0434321425040a1a152a052a2714031a7804350213051203210a152a05287327032a271823140314350213051203210a183a152a271403143508150213051203210a183815021305120321082302130321021505130))).map Grid.toRows)
private def box11439_0_gram17_run0 : Option (Grid 12) := box11439_0_gram17_run0Rows.map Grid.ofRows
private theorem box11439_0_gram17_run0_eq : (box11439_0_gram16_left.bind (run row11439Orientation.signs 32 0xa0434321425040a1a152a052a2714031a7804350213051203210a152a05287327032a271823140314350213051203210a183a152a271403143508150213051203210a183815021305120321082302130321021505130)) = box11439_0_gram17_run0 := by decide +kernel

private def box11439_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram17_run0.bind (run row11439Orientation.signs 11 0xa0434321425040a1a152a052a2714031a78043502130))).map Grid.toRows)
private def box11439_0_gram17_run32 : Option (Grid 12) := box11439_0_gram17_run32Rows.map Grid.ofRows
private theorem box11439_0_gram17_run32_eq : (box11439_0_gram17_run0.bind (run row11439Orientation.signs 11 0xa0434321425040a1a152a052a2714031a78043502130)) = box11439_0_gram17_run32 := by decide +kernel

private theorem box11439_0_gram17_run : box11439_0_gram16_left.bind (run row11439Orientation.signs 43 0xa0434321425040a1a152a052a2714031a7804350213051203210a152a05287327032a271823140314350213051203210a183a152a271403143508150213051203210a183815021305120321082302130321021505130) = box11439_0_gram17_run32 :=
  run_from_eq row11439Orientation.signs 32 11 0xa0434321425040a1a152a052a2714031a7804350213051203210a152a05287327032a271823140314350213051203210a183a152a271403143508150213051203210a183815021305120321082302130321021505130 box11439_0_gram17_run0_eq (box11439_0_gram17_run32_eq)

private def box11439_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram17_run32 0 0 3 10 (-180338888924004) false).map Grid.toRows)
private def box11439_0_gram17_left : Option (Grid 12) := box11439_0_gram17_leftRows.map Grid.ofRows
private theorem box11439_0_gram17_left_eq : splitChild? row11439Orientation.signs box11439_0_gram17_run32 0 0 3 10 (-180338888924004) false = box11439_0_gram17_left := by decide +kernel

private def box11439_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram17_run32 0 0 3 10 (-180338888924004) true).map Grid.toRows)
private def box11439_0_gram17_right : Option (Grid 12) := box11439_0_gram17_rightRows.map Grid.ofRows
private theorem box11439_0_gram17_right_eq : splitChild? row11439Orientation.signs box11439_0_gram17_run32 0 0 3 10 (-180338888924004) true = box11439_0_gram17_right := by decide +kernel

private def box11439_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram17_left.bind (run row11439Orientation.signs 32 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271823151203210a7838073817261728732713270328231213061203210425021303210607240a1a0712150a783a18351837083a04340a1815082a587a385a3a183))).map Grid.toRows)
private def box11439_0_gram18_run0 : Option (Grid 12) := box11439_0_gram18_run0Rows.map Grid.ofRows
private theorem box11439_0_gram18_run0_eq : (box11439_0_gram17_left.bind (run row11439Orientation.signs 32 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271823151203210a7838073817261728732713270328231213061203210425021303210607240a1a0712150a783a18351837083a04340a1815082a587a385a3a183)) = box11439_0_gram18_run0 := by decide +kernel

private def box11439_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram18_run0.bind (run row11439Orientation.signs 24 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271))).map Grid.toRows)
private def box11439_0_gram18_run32 : Option (Grid 12) := box11439_0_gram18_run32Rows.map Grid.ofRows
private theorem box11439_0_gram18_run32_eq : (box11439_0_gram18_run0.bind (run row11439Orientation.signs 24 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271)) = box11439_0_gram18_run32 := by decide +kernel

private theorem box11439_0_gram18_run : box11439_0_gram17_left.bind (run row11439Orientation.signs 56 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271823151203210a7838073817261728732713270328231213061203210425021303210607240a1a0712150a783a18351837083a04340a1815082a587a385a3a183) = box11439_0_gram18_run32 :=
  run_from_eq row11439Orientation.signs 32 24 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271823151203210a7838073817261728732713270328231213061203210425021303210607240a1a0712150a783a18351837083a04340a1815082a587a385a3a183 box11439_0_gram18_run0_eq (box11439_0_gram18_run32_eq)

private def box11439_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram18_run32 0 0 3 5 (-81636741907100) false).map Grid.toRows)
private def box11439_0_gram18_left : Option (Grid 12) := box11439_0_gram18_leftRows.map Grid.ofRows
private theorem box11439_0_gram18_left_eq : splitChild? row11439Orientation.signs box11439_0_gram18_run32 0 0 3 5 (-81636741907100) false = box11439_0_gram18_left := by decide +kernel

private def box11439_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram18_run32 0 0 3 5 (-81636741907100) true).map Grid.toRows)
private def box11439_0_gram18_right : Option (Grid 12) := box11439_0_gram18_rightRows.map Grid.ofRows
private theorem box11439_0_gram18_right_eq : splitChild? row11439Orientation.signs box11439_0_gram18_run32 0 0 3 5 (-81636741907100) true = box11439_0_gram18_right := by decide +kernel

private def box11439_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram18_left.bind (run row11439Orientation.signs 8 0x872121303210218782a585a387538530))).map Grid.toRows)
private def box11439_0_gram19_run0 : Option (Grid 12) := box11439_0_gram19_run0Rows.map Grid.ofRows
private theorem box11439_0_gram19_run0_eq : (box11439_0_gram18_left.bind (run row11439Orientation.signs 8 0x872121303210218782a585a387538530)) = box11439_0_gram19_run0 := by decide +kernel

private theorem box11439_0_gram19_run : box11439_0_gram18_left.bind (run row11439Orientation.signs 8 0x872121303210218782a585a387538530) = box11439_0_gram19_run0 :=
  box11439_0_gram19_run0_eq

def box11439_0_gram19 : Tree 12 := .close 8 0x872121303210218782a585a387538530
private theorem box11439_0_gram19_checked : box11439_0_gram19.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram19_run (by decide +kernel)

private def box11439_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram18_right.bind (run row11439Orientation.signs 23 0x82a686536582823186502130321082a663a485a38653645364526532603263a14251432121505130213051203210))).map Grid.toRows)
private def box11439_0_gram20_run0 : Option (Grid 12) := box11439_0_gram20_run0Rows.map Grid.ofRows
private theorem box11439_0_gram20_run0_eq : (box11439_0_gram18_right.bind (run row11439Orientation.signs 23 0x82a686536582823186502130321082a663a485a38653645364526532603263a14251432121505130213051203210)) = box11439_0_gram20_run0 := by decide +kernel

private theorem box11439_0_gram20_run : box11439_0_gram18_right.bind (run row11439Orientation.signs 23 0x82a686536582823186502130321082a663a485a38653645364526532603263a14251432121505130213051203210) = box11439_0_gram20_run0 :=
  box11439_0_gram20_run0_eq

def box11439_0_gram20 : Tree 12 := .close 23 0x82a686536582823186502130321082a663a485a38653645364526532603263a14251432121505130213051203210
private theorem box11439_0_gram20_checked : box11439_0_gram20.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram20_run (by decide +kernel)

def box11439_0_gram18 : Tree 12 := .split 56 0x65a2617276a1215021303210a783518361728732713276a185a0a07182312130a7836172a15287327132703276a1a271823151203210a7838073817261728732713270328231213061203210425021303210607240a1a0712150a783a18351837083a04340a1815082a587a385a3a183 3 5 (-81636741907100) box11439_0_gram19 box11439_0_gram20
private theorem box11439_0_gram18_checked : box11439_0_gram18.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram17_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram18_run box11439_0_gram18_left_eq box11439_0_gram18_right_eq box11439_0_gram19_checked box11439_0_gram20_checked

private def box11439_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram17_right.bind (run row11439Orientation.signs 25 0x52a1a25151a0a15021305120321021a5a043432151a021304210321021a5a04340a1a271432151a04250a150a183a04340a1))).map Grid.toRows)
private def box11439_0_gram21_run0 : Option (Grid 12) := box11439_0_gram21_run0Rows.map Grid.ofRows
private theorem box11439_0_gram21_run0_eq : (box11439_0_gram17_right.bind (run row11439Orientation.signs 25 0x52a1a25151a0a15021305120321021a5a043432151a021304210321021a5a04340a1a271432151a04250a150a183a04340a1)) = box11439_0_gram21_run0 := by decide +kernel

private theorem box11439_0_gram21_run : box11439_0_gram17_right.bind (run row11439Orientation.signs 25 0x52a1a25151a0a15021305120321021a5a043432151a021304210321021a5a04340a1a271432151a04250a150a183a04340a1) = box11439_0_gram21_run0 :=
  box11439_0_gram21_run0_eq

def box11439_0_gram21 : Tree 12 := .close 25 0x52a1a25151a0a15021305120321021a5a043432151a021304210321021a5a04340a1a271432151a04250a150a183a04340a1
private theorem box11439_0_gram21_checked : box11439_0_gram21.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram21_run (by decide +kernel)

def box11439_0_gram17 : Tree 12 := .split 43 0xa0434321425040a1a152a052a2714031a7804350213051203210a152a05287327032a271823140314350213051203210a183a152a271403143508150213051203210a183815021305120321082302130321021505130 3 10 (-180338888924004) box11439_0_gram18 box11439_0_gram21
private theorem box11439_0_gram17_checked : box11439_0_gram17.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram17_run box11439_0_gram17_left_eq box11439_0_gram17_right_eq box11439_0_gram18_checked box11439_0_gram21_checked

private def box11439_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram16_right.bind (run row11439Orientation.signs 7 0xa052a271a1837053815021505130))).map Grid.toRows)
private def box11439_0_gram22_run0 : Option (Grid 12) := box11439_0_gram22_run0Rows.map Grid.ofRows
private theorem box11439_0_gram22_run0_eq : (box11439_0_gram16_right.bind (run row11439Orientation.signs 7 0xa052a271a1837053815021505130)) = box11439_0_gram22_run0 := by decide +kernel

private theorem box11439_0_gram22_run : box11439_0_gram16_right.bind (run row11439Orientation.signs 7 0xa052a271a1837053815021505130) = box11439_0_gram22_run0 :=
  box11439_0_gram22_run0_eq

private def box11439_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram22_run0 0 0 3 10 (-180338888924004) false).map Grid.toRows)
private def box11439_0_gram22_left : Option (Grid 12) := box11439_0_gram22_leftRows.map Grid.ofRows
private theorem box11439_0_gram22_left_eq : splitChild? row11439Orientation.signs box11439_0_gram22_run0 0 0 3 10 (-180338888924004) false = box11439_0_gram22_left := by decide +kernel

private def box11439_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram22_run0 0 0 3 10 (-180338888924004) true).map Grid.toRows)
private def box11439_0_gram22_right : Option (Grid 12) := box11439_0_gram22_rightRows.map Grid.ofRows
private theorem box11439_0_gram22_right_eq : splitChild? row11439Orientation.signs box11439_0_gram22_run0 0 0 3 10 (-180338888924004) true = box11439_0_gram22_right := by decide +kernel

private def box11439_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram22_left.bind (run row11439Orientation.signs 32 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183a07343214250215021303210a78351838172873282502130321040a18271823021303210a07360722150a18351837083a052a271815082a587a385a3a183a753))).map Grid.toRows)
private def box11439_0_gram23_run0 : Option (Grid 12) := box11439_0_gram23_run0Rows.map Grid.ofRows
private theorem box11439_0_gram23_run0_eq : (box11439_0_gram22_left.bind (run row11439Orientation.signs 32 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183a07343214250215021303210a78351838172873282502130321040a18271823021303210a07360722150a18351837083a052a271815082a587a385a3a183a753)) = box11439_0_gram23_run0 := by decide +kernel

private def box11439_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram23_run0.bind (run row11439Orientation.signs 20 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183))).map Grid.toRows)
private def box11439_0_gram23_run32 : Option (Grid 12) := box11439_0_gram23_run32Rows.map Grid.ofRows
private theorem box11439_0_gram23_run32_eq : (box11439_0_gram23_run0.bind (run row11439Orientation.signs 20 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183)) = box11439_0_gram23_run32 := by decide +kernel

private theorem box11439_0_gram23_run : box11439_0_gram22_left.bind (run row11439Orientation.signs 52 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183a07343214250215021303210a78351838172873282502130321040a18271823021303210a07360722150a18351837083a052a271815082a587a385a3a183a753) = box11439_0_gram23_run32 :=
  run_from_eq row11439Orientation.signs 32 20 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183a07343214250215021303210a78351838172873282502130321040a18271823021303210a07360722150a18351837083a052a271815082a587a385a3a183a753 box11439_0_gram23_run0_eq (box11439_0_gram23_run32_eq)

private def box11439_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram23_run32 0 0 3 5 (-81636741907100) false).map Grid.toRows)
private def box11439_0_gram23_left : Option (Grid 12) := box11439_0_gram23_leftRows.map Grid.ofRows
private theorem box11439_0_gram23_left_eq : splitChild? row11439Orientation.signs box11439_0_gram23_run32 0 0 3 5 (-81636741907100) false = box11439_0_gram23_left := by decide +kernel

private def box11439_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram23_run32 0 0 3 5 (-81636741907100) true).map Grid.toRows)
private def box11439_0_gram23_right : Option (Grid 12) := box11439_0_gram23_rightRows.map Grid.ofRows
private theorem box11439_0_gram23_right_eq : splitChild? row11439Orientation.signs box11439_0_gram23_run32 0 0 3 5 (-81636741907100) true = box11439_0_gram23_right := by decide +kernel

private def box11439_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530))).map Grid.toRows)
private def box11439_0_gram24_run0 : Option (Grid 12) := box11439_0_gram24_run0Rows.map Grid.ofRows
private theorem box11439_0_gram24_run0_eq : (box11439_0_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530)) = box11439_0_gram24_run0 := by decide +kernel

private theorem box11439_0_gram24_run : box11439_0_gram23_left.bind (run row11439Orientation.signs 6 0xa87585a3a783a75387538530) = box11439_0_gram24_run0 :=
  box11439_0_gram24_run0_eq

def box11439_0_gram24 : Tree 12 := .close 6 0xa87585a3a783a75387538530
private theorem box11439_0_gram24_checked : box11439_0_gram24.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram24_run (by decide +kernel)

private def box11439_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram23_right.bind (run row11439Orientation.signs 32 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a073867261728732603276a18670825021502130321063a451837083875380538172617276a14321215021306420612082a585a35183a7536172703260323250215051302130))).map Grid.toRows)
private def box11439_0_gram25_run0 : Option (Grid 12) := box11439_0_gram25_run0Rows.map Grid.ofRows
private theorem box11439_0_gram25_run0_eq : (box11439_0_gram23_right.bind (run row11439Orientation.signs 32 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a073867261728732603276a18670825021502130321063a451837083875380538172617276a14321215021306420612082a585a35183a7536172703260323250215051302130)) = box11439_0_gram25_run0 := by decide +kernel

private def box11439_0_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram25_run0.bind (run row11439Orientation.signs 32 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a07386726172))).map Grid.toRows)
private def box11439_0_gram25_run32 : Option (Grid 12) := box11439_0_gram25_run32Rows.map Grid.ofRows
private theorem box11439_0_gram25_run32_eq : (box11439_0_gram25_run0.bind (run row11439Orientation.signs 32 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a07386726172)) = box11439_0_gram25_run32 := by decide +kernel

private def box11439_0_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram25_run32.bind (run row11439Orientation.signs 6 0x8210218782a672a5a7857285))).map Grid.toRows)
private def box11439_0_gram25_run64 : Option (Grid 12) := box11439_0_gram25_run64Rows.map Grid.ofRows
private theorem box11439_0_gram25_run64_eq : (box11439_0_gram25_run32.bind (run row11439Orientation.signs 6 0x8210218782a672a5a7857285)) = box11439_0_gram25_run64 := by decide +kernel

private theorem box11439_0_gram25_run : box11439_0_gram23_right.bind (run row11439Orientation.signs 70 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a073867261728732603276a18670825021502130321063a451837083875380538172617276a14321215021306420612082a585a35183a7536172703260323250215051302130) = box11439_0_gram25_run64 :=
  run_from_eq row11439Orientation.signs 32 38 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a073867261728732603276a18670825021502130321063a451837083875380538172617276a14321215021306420612082a585a35183a7536172703260323250215051302130 box11439_0_gram25_run0_eq (run_from_eq row11439Orientation.signs 32 6 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a07386726172 box11439_0_gram25_run32_eq (box11439_0_gram25_run64_eq))

def box11439_0_gram25 : Tree 12 := .close 70 0x8210218782a672a5a78572858753865280528732653281327132823165a0213085203210218782a66385608586536582805260526532713263a165a021306520321060a882a6a073867261728732603276a18670825021502130321063a451837083875380538172617276a14321215021306420612082a585a35183a7536172703260323250215051302130
private theorem box11439_0_gram25_checked : box11439_0_gram25.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram25_run (by decide +kernel)

def box11439_0_gram23 : Tree 12 := .split 52 0x63a443213240213064206032432142503240213063a440a14321425032406420a183817240a1a183a07343214250215021303210a78351838172873282502130321040a18271823021303210a07360722150a18351837083a052a271815082a587a385a3a183a753 3 5 (-81636741907100) box11439_0_gram24 box11439_0_gram25
private theorem box11439_0_gram23_checked : box11439_0_gram23.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram23_run box11439_0_gram23_left_eq box11439_0_gram23_right_eq box11439_0_gram24_checked box11439_0_gram25_checked

private def box11439_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram22_right.bind (run row11439Orientation.signs 32 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a49143a04365a240a1a2414321425082302130321021a4a07340a1a27142502150a18351837083a05240a1a2714031a7804350815093a887a385a3a183a073a753))).map Grid.toRows)
private def box11439_0_gram26_run0 : Option (Grid 12) := box11439_0_gram26_run0Rows.map Grid.ofRows
private theorem box11439_0_gram26_run0_eq : (box11439_0_gram22_right.bind (run row11439Orientation.signs 32 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a49143a04365a240a1a2414321425082302130321021a4a07340a1a27142502150a18351837083a05240a1a2714031a7804350815093a887a385a3a183a073a753)) = box11439_0_gram26_run0 := by decide +kernel

private def box11439_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram26_run0.bind (run row11439Orientation.signs 32 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a4))).map Grid.toRows)
private def box11439_0_gram26_run32 : Option (Grid 12) := box11439_0_gram26_run32Rows.map Grid.ofRows
private theorem box11439_0_gram26_run32_eq : (box11439_0_gram26_run0.bind (run row11439Orientation.signs 32 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a4)) = box11439_0_gram26_run32 := by decide +kernel

private def box11439_0_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram26_run32.bind (run row11439Orientation.signs 32 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a1))).map Grid.toRows)
private def box11439_0_gram26_run64 : Option (Grid 12) := box11439_0_gram26_run64Rows.map Grid.ofRows
private theorem box11439_0_gram26_run64_eq : (box11439_0_gram26_run32.bind (run row11439Orientation.signs 32 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a1)) = box11439_0_gram26_run64 := by decide +kernel

private def box11439_0_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram26_run64.bind (run row11439Orientation.signs 3 0x63a463949653))).map Grid.toRows)
private def box11439_0_gram26_run96 : Option (Grid 12) := box11439_0_gram26_run96Rows.map Grid.ofRows
private theorem box11439_0_gram26_run96_eq : (box11439_0_gram26_run64.bind (run row11439Orientation.signs 3 0x63a463949653)) = box11439_0_gram26_run96 := by decide +kernel

private theorem box11439_0_gram26_run : box11439_0_gram22_right.bind (run row11439Orientation.signs 99 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a49143a04365a240a1a2414321425082302130321021a4a07340a1a27142502150a18351837083a05240a1a2714031a7804350815093a887a385a3a183a073a753) = box11439_0_gram26_run96 :=
  run_from_eq row11439Orientation.signs 32 67 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a49143a04365a240a1a2414321425082302130321021a4a07340a1a27142502150a18351837083a05240a1a2714031a7804350815093a887a385a3a183a073a753 box11439_0_gram26_run0_eq (run_from_eq row11439Orientation.signs 32 35 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a4 box11439_0_gram26_run32_eq (run_from_eq row11439Orientation.signs 32 3 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a1 box11439_0_gram26_run64_eq (box11439_0_gram26_run96_eq)))

def box11439_0_gram26 : Tree 12 := .close 99 0x63a46394965395436582938286529532643242a18231432185a065a064a0213063205310321060a892b682a6b276a47586a463a421a4a75380539243a04374326432813276a142a1432185a084a051a0825021306120a7105310321082a5608563a421a4a04365a261726452703242a140a1a2419241432151a04250a15051402130321021a49143a04365a240a1a2414321425082302130321021a4a07340a1a27142502150a18351837083a05240a1a2714031a7804350815093a887a385a3a183a073a753
private theorem box11439_0_gram26_checked : box11439_0_gram26.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram26_run (by decide +kernel)

def box11439_0_gram22 : Tree 12 := .split 7 0xa052a271a1837053815021505130 3 10 (-180338888924004) box11439_0_gram23 box11439_0_gram26
private theorem box11439_0_gram22_checked : box11439_0_gram22.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram22_run box11439_0_gram22_left_eq box11439_0_gram22_right_eq box11439_0_gram23_checked box11439_0_gram26_checked

def box11439_0_gram16 : Tree 12 := .split 2 0x85a34253 0 5 (85065168438236) box11439_0_gram17 box11439_0_gram22
private theorem box11439_0_gram16_checked : box11439_0_gram16.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram16_run box11439_0_gram16_left_eq box11439_0_gram16_right_eq box11439_0_gram17_checked box11439_0_gram22_checked

private def box11439_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram15_right.bind (run row11439Orientation.signs 16 0x4051213051203210a183a073a7538172703282302130321082a5857321505130))).map Grid.toRows)
private def box11439_0_gram27_run0 : Option (Grid 12) := box11439_0_gram27_run0Rows.map Grid.ofRows
private theorem box11439_0_gram27_run0_eq : (box11439_0_gram15_right.bind (run row11439Orientation.signs 16 0x4051213051203210a183a073a7538172703282302130321082a5857321505130)) = box11439_0_gram27_run0 := by decide +kernel

private theorem box11439_0_gram27_run : box11439_0_gram15_right.bind (run row11439Orientation.signs 16 0x4051213051203210a183a073a7538172703282302130321082a5857321505130) = box11439_0_gram27_run0 :=
  box11439_0_gram27_run0_eq

private def box11439_0_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram27_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11439_0_gram27_left : Option (Grid 12) := box11439_0_gram27_leftRows.map Grid.ofRows
private theorem box11439_0_gram27_left_eq : splitChild? row11439Orientation.signs box11439_0_gram27_run0 0 0 0 5 (85065168438236) false = box11439_0_gram27_left := by decide +kernel

private def box11439_0_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram27_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11439_0_gram27_right : Option (Grid 12) := box11439_0_gram27_rightRows.map Grid.ofRows
private theorem box11439_0_gram27_right_eq : splitChild? row11439Orientation.signs box11439_0_gram27_run0 0 0 0 5 (85065168438236) true = box11439_0_gram27_right := by decide +kernel

private def box11439_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130))).map Grid.toRows)
private def box11439_0_gram28_run0 : Option (Grid 12) := box11439_0_gram28_run0Rows.map Grid.ofRows
private theorem box11439_0_gram28_run0_eq : (box11439_0_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130)) = box11439_0_gram28_run0 := by decide +kernel

private theorem box11439_0_gram28_run : box11439_0_gram27_left.bind (run row11439Orientation.signs 4 0x5320321021505130) = box11439_0_gram28_run0 :=
  box11439_0_gram28_run0_eq

def box11439_0_gram28 : Tree 12 := .close 4 0x5320321021505130
private theorem box11439_0_gram28_checked : box11439_0_gram28.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram27_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram28_run (by decide +kernel)

private def box11439_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram27_right.bind (run row11439Orientation.signs 32 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231432184a02130532061203210a1834253405391438143a043a0527132a271432184a021303210a183425381726172a052a2714051432142503250215051304320))).map Grid.toRows)
private def box11439_0_gram29_run0 : Option (Grid 12) := box11439_0_gram29_run0Rows.map Grid.ofRows
private theorem box11439_0_gram29_run0_eq : (box11439_0_gram27_right.bind (run row11439Orientation.signs 32 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231432184a02130532061203210a1834253405391438143a043a0527132a271432184a021303210a183425381726172a052a2714051432142503250215051304320)) = box11439_0_gram29_run0 := by decide +kernel

private def box11439_0_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram29_run0.bind (run row11439Orientation.signs 32 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231))).map Grid.toRows)
private def box11439_0_gram29_run32 : Option (Grid 12) := box11439_0_gram29_run32Rows.map Grid.ofRows
private theorem box11439_0_gram29_run32_eq : (box11439_0_gram29_run0.bind (run row11439Orientation.signs 32 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231)) = box11439_0_gram29_run32 := by decide +kernel

private def box11439_0_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram29_run32.bind (run row11439Orientation.signs 21 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a1))).map Grid.toRows)
private def box11439_0_gram29_run64 : Option (Grid 12) := box11439_0_gram29_run64Rows.map Grid.ofRows
private theorem box11439_0_gram29_run64_eq : (box11439_0_gram29_run32.bind (run row11439Orientation.signs 21 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a1)) = box11439_0_gram29_run64 := by decide +kernel

private theorem box11439_0_gram29_run : box11439_0_gram27_right.bind (run row11439Orientation.signs 85 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231432184a02130532061203210a1834253405391438143a043a0527132a271432184a021303210a183425381726172a052a2714051432142503250215051304320) = box11439_0_gram29_run64 :=
  run_from_eq row11439Orientation.signs 32 53 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231432184a02130532061203210a1834253405391438143a043a0527132a271432184a021303210a183425381726172a052a2714051432142503250215051304320 box11439_0_gram29_run0_eq (run_from_eq row11439Orientation.signs 32 21 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231 box11439_0_gram29_run32_eq (box11439_0_gram29_run64_eq))

def box11439_0_gram29 : Tree 12 := .close 85 0x9263965395439243938282314321213092b682a6b276638563a4865342539243853265326432813276a15310321082a663a586534253637261726452653276a16571432185a0213053205120321063a4a1838073a75342538143a04361727132703276a1a27192418231432184a02130532061203210a1834253405391438143a043a0527132a271432184a021303210a183425381726172a052a2714051432142503250215051304320
private theorem box11439_0_gram29_checked : box11439_0_gram29.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram27_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram29_run (by decide +kernel)

def box11439_0_gram27 : Tree 12 := .split 16 0x4051213051203210a183a073a7538172703282302130321082a5857321505130 0 5 (85065168438236) box11439_0_gram28 box11439_0_gram29
private theorem box11439_0_gram27_checked : box11439_0_gram27.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram27_run box11439_0_gram27_left_eq box11439_0_gram27_right_eq box11439_0_gram28_checked box11439_0_gram29_checked

def box11439_0_gram15 : Tree 12 := .split 5 0x6072708393a887a3a753 3 5 (-58990231335756) box11439_0_gram16 box11439_0_gram27
private theorem box11439_0_gram15_checked : box11439_0_gram15.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram15_run box11439_0_gram15_left_eq box11439_0_gram15_right_eq box11439_0_gram16_checked box11439_0_gram27_checked

private theorem box11439_0_gram30_run : box11439_0_gram14_right.bind (run row11439Orientation.signs 0 0x0) = box11439_0_gram14_right :=
  run_from_zero row11439Orientation.signs 0 box11439_0_gram14_right

private def box11439_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram14_right 0 0 3 5 (-58946565276177) false).map Grid.toRows)
private def box11439_0_gram30_left : Option (Grid 12) := box11439_0_gram30_leftRows.map Grid.ofRows
private theorem box11439_0_gram30_left_eq : splitChild? row11439Orientation.signs box11439_0_gram14_right 0 0 3 5 (-58946565276177) false = box11439_0_gram30_left := by decide +kernel

private def box11439_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram14_right 0 0 3 5 (-58946565276177) true).map Grid.toRows)
private def box11439_0_gram30_right : Option (Grid 12) := box11439_0_gram30_rightRows.map Grid.ofRows
private theorem box11439_0_gram30_right_eq : splitChild? row11439Orientation.signs box11439_0_gram14_right 0 0 3 5 (-58946565276177) true = box11439_0_gram30_right := by decide +kernel

private def box11439_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253))).map Grid.toRows)
private def box11439_0_gram31_run0 : Option (Grid 12) := box11439_0_gram31_run0Rows.map Grid.ofRows
private theorem box11439_0_gram31_run0_eq : (box11439_0_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253)) = box11439_0_gram31_run0 := by decide +kernel

private theorem box11439_0_gram31_run : box11439_0_gram30_left.bind (run row11439Orientation.signs 5 0x7083875385a3a7534253) = box11439_0_gram31_run0 :=
  box11439_0_gram31_run0_eq

private def box11439_0_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram31_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11439_0_gram31_left : Option (Grid 12) := box11439_0_gram31_leftRows.map Grid.ofRows
private theorem box11439_0_gram31_left_eq : splitChild? row11439Orientation.signs box11439_0_gram31_run0 0 0 0 5 (85065168438236) false = box11439_0_gram31_left := by decide +kernel

private def box11439_0_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram31_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11439_0_gram31_right : Option (Grid 12) := box11439_0_gram31_rightRows.map Grid.ofRows
private theorem box11439_0_gram31_right_eq : splitChild? row11439Orientation.signs box11439_0_gram31_run0 0 0 0 5 (85065168438236) true = box11439_0_gram31_right := by decide +kernel

private def box11439_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram31_left.bind (run row11439Orientation.signs 32 0xa4304320a47540a3a043743240a14321425021502130a71032105183a073a152a05240a1a2714031a72185a04350a183a073a152a0527032a271a7218150213051203210a183a273325021303210815021505130))).map Grid.toRows)
private def box11439_0_gram32_run0 : Option (Grid 12) := box11439_0_gram32_run0Rows.map Grid.ofRows
private theorem box11439_0_gram32_run0_eq : (box11439_0_gram31_left.bind (run row11439Orientation.signs 32 0xa4304320a47540a3a043743240a14321425021502130a71032105183a073a152a05240a1a2714031a72185a04350a183a073a152a0527032a271a7218150213051203210a183a273325021303210815021505130)) = box11439_0_gram32_run0 := by decide +kernel

private def box11439_0_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram32_run0.bind (run row11439Orientation.signs 10 0xa4304320a47540a3a043743240a1432142502150))).map Grid.toRows)
private def box11439_0_gram32_run32 : Option (Grid 12) := box11439_0_gram32_run32Rows.map Grid.ofRows
private theorem box11439_0_gram32_run32_eq : (box11439_0_gram32_run0.bind (run row11439Orientation.signs 10 0xa4304320a47540a3a043743240a1432142502150)) = box11439_0_gram32_run32 := by decide +kernel

private theorem box11439_0_gram32_run : box11439_0_gram31_left.bind (run row11439Orientation.signs 42 0xa4304320a47540a3a043743240a14321425021502130a71032105183a073a152a05240a1a2714031a72185a04350a183a073a152a0527032a271a7218150213051203210a183a273325021303210815021505130) = box11439_0_gram32_run32 :=
  run_from_eq row11439Orientation.signs 32 10 0xa4304320a47540a3a043743240a14321425021502130a71032105183a073a152a05240a1a2714031a72185a04350a183a073a152a0527032a271a7218150213051203210a183a273325021303210815021505130 box11439_0_gram32_run0_eq (box11439_0_gram32_run32_eq)

def box11439_0_gram32 : Tree 12 := .close 42 0xa4304320a47540a3a043743240a14321425021502130a71032105183a073a152a05240a1a2714031a72185a04350a183a073a152a0527032a271a7218150213051203210a183a273325021303210815021505130
private theorem box11439_0_gram32_checked : box11439_0_gram32.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram31_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram32_run (by decide +kernel)

private def box11439_0_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram31_right.bind (run row11439Orientation.signs 3 0x705281505130))).map Grid.toRows)
private def box11439_0_gram33_run0 : Option (Grid 12) := box11439_0_gram33_run0Rows.map Grid.ofRows
private theorem box11439_0_gram33_run0_eq : (box11439_0_gram31_right.bind (run row11439Orientation.signs 3 0x705281505130)) = box11439_0_gram33_run0 := by decide +kernel

private theorem box11439_0_gram33_run : box11439_0_gram31_right.bind (run row11439Orientation.signs 3 0x705281505130) = box11439_0_gram33_run0 :=
  box11439_0_gram33_run0_eq

private def box11439_0_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram33_run0 0 0 3 10 (-132702028681120) false).map Grid.toRows)
private def box11439_0_gram33_left : Option (Grid 12) := box11439_0_gram33_leftRows.map Grid.ofRows
private theorem box11439_0_gram33_left_eq : splitChild? row11439Orientation.signs box11439_0_gram33_run0 0 0 3 10 (-132702028681120) false = box11439_0_gram33_left := by decide +kernel

private def box11439_0_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram33_run0 0 0 3 10 (-132702028681120) true).map Grid.toRows)
private def box11439_0_gram33_right : Option (Grid 12) := box11439_0_gram33_rightRows.map Grid.ofRows
private theorem box11439_0_gram33_right_eq : splitChild? row11439Orientation.signs box11439_0_gram33_run0 0 0 3 10 (-132702028681120) true = box11439_0_gram33_right := by decide +kernel

private def box11439_0_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram33_left.bind (run row11439Orientation.signs 22 0xa043a051403143a051a0a1304320a07340a1a78070a5a18351837083a052a271815087a385a3a183a073a753))).map Grid.toRows)
private def box11439_0_gram34_run0 : Option (Grid 12) := box11439_0_gram34_run0Rows.map Grid.ofRows
private theorem box11439_0_gram34_run0_eq : (box11439_0_gram33_left.bind (run row11439Orientation.signs 22 0xa043a051403143a051a0a1304320a07340a1a78070a5a18351837083a052a271815087a385a3a183a073a753)) = box11439_0_gram34_run0 := by decide +kernel

private theorem box11439_0_gram34_run : box11439_0_gram33_left.bind (run row11439Orientation.signs 22 0xa043a051403143a051a0a1304320a07340a1a78070a5a18351837083a052a271815087a385a3a183a073a753) = box11439_0_gram34_run0 :=
  box11439_0_gram34_run0_eq

def box11439_0_gram34 : Tree 12 := .close 22 0xa043a051403143a051a0a1304320a07340a1a78070a5a18351837083a052a271815087a385a3a183a073a753
private theorem box11439_0_gram34_checked : box11439_0_gram34.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram33_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram34_run (by decide +kernel)

private def box11439_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram33_right.bind (run row11439Orientation.signs 8 0x723070a832a5a052a271a183a073a753))).map Grid.toRows)
private def box11439_0_gram35_run0 : Option (Grid 12) := box11439_0_gram35_run0Rows.map Grid.ofRows
private theorem box11439_0_gram35_run0_eq : (box11439_0_gram33_right.bind (run row11439Orientation.signs 8 0x723070a832a5a052a271a183a073a753)) = box11439_0_gram35_run0 := by decide +kernel

private theorem box11439_0_gram35_run : box11439_0_gram33_right.bind (run row11439Orientation.signs 8 0x723070a832a5a052a271a183a073a753) = box11439_0_gram35_run0 :=
  box11439_0_gram35_run0_eq

def box11439_0_gram35 : Tree 12 := .close 8 0x723070a832a5a052a271a183a073a753
private theorem box11439_0_gram35_checked : box11439_0_gram35.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram33_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram35_run (by decide +kernel)

def box11439_0_gram33 : Tree 12 := .split 3 0x705281505130 3 10 (-132702028681120) box11439_0_gram34 box11439_0_gram35
private theorem box11439_0_gram33_checked : box11439_0_gram33.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram31_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram33_run box11439_0_gram33_left_eq box11439_0_gram33_right_eq box11439_0_gram34_checked box11439_0_gram35_checked

def box11439_0_gram31 : Tree 12 := .split 5 0x7083875385a3a7534253 0 5 (85065168438236) box11439_0_gram32 box11439_0_gram33
private theorem box11439_0_gram31_checked : box11439_0_gram31.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram30_left = true :=
  Tree.checkToFrom_split_eq box11439_0_gram31_run box11439_0_gram31_left_eq box11439_0_gram31_right_eq box11439_0_gram32_checked box11439_0_gram33_checked

private def box11439_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram30_right.bind (run row11439Orientation.signs 14 0x213051203210a27340512130512032102130321085a3a75321505130))).map Grid.toRows)
private def box11439_0_gram36_run0 : Option (Grid 12) := box11439_0_gram36_run0Rows.map Grid.ofRows
private theorem box11439_0_gram36_run0_eq : (box11439_0_gram30_right.bind (run row11439Orientation.signs 14 0x213051203210a27340512130512032102130321085a3a75321505130)) = box11439_0_gram36_run0 := by decide +kernel

private theorem box11439_0_gram36_run : box11439_0_gram30_right.bind (run row11439Orientation.signs 14 0x213051203210a27340512130512032102130321085a3a75321505130) = box11439_0_gram36_run0 :=
  box11439_0_gram36_run0_eq

private def box11439_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram36_run0 0 0 0 5 (85065168438236) false).map Grid.toRows)
private def box11439_0_gram36_left : Option (Grid 12) := box11439_0_gram36_leftRows.map Grid.ofRows
private theorem box11439_0_gram36_left_eq : splitChild? row11439Orientation.signs box11439_0_gram36_run0 0 0 0 5 (85065168438236) false = box11439_0_gram36_left := by decide +kernel

private def box11439_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_0_gram36_run0 0 0 0 5 (85065168438236) true).map Grid.toRows)
private def box11439_0_gram36_right : Option (Grid 12) := box11439_0_gram36_rightRows.map Grid.ofRows
private theorem box11439_0_gram36_right_eq : splitChild? row11439Orientation.signs box11439_0_gram36_run0 0 0 0 5 (85065168438236) true = box11439_0_gram36_right := by decide +kernel

private def box11439_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram36_left.bind (run row11439Orientation.signs 5 0x312032a5a25321505320))).map Grid.toRows)
private def box11439_0_gram37_run0 : Option (Grid 12) := box11439_0_gram37_run0Rows.map Grid.ofRows
private theorem box11439_0_gram37_run0_eq : (box11439_0_gram36_left.bind (run row11439Orientation.signs 5 0x312032a5a25321505320)) = box11439_0_gram37_run0 := by decide +kernel

private theorem box11439_0_gram37_run : box11439_0_gram36_left.bind (run row11439Orientation.signs 5 0x312032a5a25321505320) = box11439_0_gram37_run0 :=
  box11439_0_gram37_run0_eq

def box11439_0_gram37 : Tree 12 := .close 5 0x312032a5a25321505320
private theorem box11439_0_gram37_checked : box11439_0_gram37.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box11439_0_gram37_run (by decide +kernel)

private def box11439_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_0_gram36_right.bind (run row11439Orientation.signs 22 0x421040a3a352a05240a14321a13021303210a1834253a243a043a152a0524051432142508150215051304320))).map Grid.toRows)
private def box11439_0_gram38_run0 : Option (Grid 12) := box11439_0_gram38_run0Rows.map Grid.ofRows
private theorem box11439_0_gram38_run0_eq : (box11439_0_gram36_right.bind (run row11439Orientation.signs 22 0x421040a3a352a05240a14321a13021303210a1834253a243a043a152a0524051432142508150215051304320)) = box11439_0_gram38_run0 := by decide +kernel

private theorem box11439_0_gram38_run : box11439_0_gram36_right.bind (run row11439Orientation.signs 22 0x421040a3a352a05240a14321a13021303210a1834253a243a043a152a0524051432142508150215051304320) = box11439_0_gram38_run0 :=
  box11439_0_gram38_run0_eq

def box11439_0_gram38 : Tree 12 := .close 22 0x421040a3a352a05240a14321a13021303210a1834253a243a043a152a0524051432142508150215051304320
private theorem box11439_0_gram38_checked : box11439_0_gram38.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box11439_0_gram38_run (by decide +kernel)

def box11439_0_gram36 : Tree 12 := .split 14 0x213051203210a27340512130512032102130321085a3a75321505130 0 5 (85065168438236) box11439_0_gram37 box11439_0_gram38
private theorem box11439_0_gram36_checked : box11439_0_gram36.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram30_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram36_run box11439_0_gram36_left_eq box11439_0_gram36_right_eq box11439_0_gram37_checked box11439_0_gram38_checked

def box11439_0_gram30 : Tree 12 := .split 0 0x0 3 5 (-58946565276177) box11439_0_gram31 box11439_0_gram36
private theorem box11439_0_gram30_checked : box11439_0_gram30.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram30_run box11439_0_gram30_left_eq box11439_0_gram30_right_eq box11439_0_gram31_checked box11439_0_gram36_checked

def box11439_0_gram14 : Tree 12 := .split 0 0x0 3 10 (-156520458802562) box11439_0_gram15 box11439_0_gram30
private theorem box11439_0_gram14_checked : box11439_0_gram14.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram14_run box11439_0_gram14_left_eq box11439_0_gram14_right_eq box11439_0_gram15_checked box11439_0_gram30_checked

def box11439_0_gram12 : Tree 12 := .split 0 0x0 0 5 (61246738316794) box11439_0_gram13 box11439_0_gram14
theorem box11439_0_gram12_checked : box11439_0_gram12.checkToFrom row11439Orientation.signs (fun _ => false) box11439_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11439_0_gram12_run box11439_0_gram12_left_eq box11439_0_gram12_right_eq box11439_0_gram13_checked box11439_0_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
