module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1622_run : box17503_11_gram1621_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1621_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1621_left

private def box17503_11_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1621_left 0 0 1 8 (175158244879040) false).map Grid.toRows)
private def box17503_11_gram1622_left : Option (Grid 11) := box17503_11_gram1622_leftRows.map Grid.ofRows
private theorem box17503_11_gram1622_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1621_left 0 0 1 8 (175158244879040) false = box17503_11_gram1622_left := by decide +kernel

private def box17503_11_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1621_left 0 0 1 8 (175158244879040) true).map Grid.toRows)
private def box17503_11_gram1622_right : Option (Grid 11) := box17503_11_gram1622_rightRows.map Grid.ofRows
private theorem box17503_11_gram1622_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1621_left 0 0 1 8 (175158244879040) true = box17503_11_gram1622_right := by decide +kernel

private def box17503_11_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1622_left.bind (run row17503Orientation.signs 7 0x9041918484a040a1a081a0838031))).map Grid.toRows)
private def box17503_11_gram1623_run0 : Option (Grid 11) := box17503_11_gram1623_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1623_run0_eq : (box17503_11_gram1622_left.bind (run row17503Orientation.signs 7 0x9041918484a040a1a081a0838031)) = box17503_11_gram1623_run0 := by decide +kernel

private theorem box17503_11_gram1623_run : box17503_11_gram1622_left.bind (run row17503Orientation.signs 7 0x9041918484a040a1a081a0838031) = box17503_11_gram1623_run0 :=
  box17503_11_gram1623_run0_eq

private def box17503_11_gram1623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1623_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1623_left : Option (Grid 11) := box17503_11_gram1623_leftRows.map Grid.ofRows
private theorem box17503_11_gram1623_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1623_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram1623_left := by decide +kernel

private def box17503_11_gram1623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1623_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1623_right : Option (Grid 11) := box17503_11_gram1623_rightRows.map Grid.ofRows
private theorem box17503_11_gram1623_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1623_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram1623_right := by decide +kernel

private def box17503_11_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1623_left.bind (run row17503Orientation.signs 3 0xa28587a3a381))).map Grid.toRows)
private def box17503_11_gram1624_run0 : Option (Grid 11) := box17503_11_gram1624_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1624_run0_eq : (box17503_11_gram1623_left.bind (run row17503Orientation.signs 3 0xa28587a3a381)) = box17503_11_gram1624_run0 := by decide +kernel

private theorem box17503_11_gram1624_run : box17503_11_gram1623_left.bind (run row17503Orientation.signs 3 0xa28587a3a381) = box17503_11_gram1624_run0 :=
  box17503_11_gram1624_run0_eq

private def box17503_11_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1624_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1624_left : Option (Grid 11) := box17503_11_gram1624_leftRows.map Grid.ofRows
private theorem box17503_11_gram1624_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1624_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1624_left := by decide +kernel

private def box17503_11_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1624_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1624_right : Option (Grid 11) := box17503_11_gram1624_rightRows.map Grid.ofRows
private theorem box17503_11_gram1624_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1624_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1624_right := by decide +kernel

private def box17503_11_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1624_left.bind (run row17503Orientation.signs 8 0x312021a992769184a97484a174a197817481a251723071a851a8a18791837083817387a1))).map Grid.toRows)
private def box17503_11_gram1625_run0 : Option (Grid 11) := box17503_11_gram1625_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1625_run0_eq : (box17503_11_gram1624_left.bind (run row17503Orientation.signs 8 0x312021a992769184a97484a174a197817481a251723071a851a8a18791837083817387a1)) = box17503_11_gram1625_run0 := by decide +kernel

private def box17503_11_gram1625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1625_run0.bind (run row17503Orientation.signs 8 0x312021a992769184a97484a174a197817481a251))).map Grid.toRows)
private def box17503_11_gram1625_run8 : Option (Grid 11) := box17503_11_gram1625_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1625_run8_eq : (box17503_11_gram1625_run0.bind (run row17503Orientation.signs 8 0x312021a992769184a97484a174a197817481a251)) = box17503_11_gram1625_run8 := by decide +kernel

private def box17503_11_gram1625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1625_run8.bind (run row17503Orientation.signs 2 0x312021a9))).map Grid.toRows)
private def box17503_11_gram1625_run16 : Option (Grid 11) := box17503_11_gram1625_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1625_run16_eq : (box17503_11_gram1625_run8.bind (run row17503Orientation.signs 2 0x312021a9)) = box17503_11_gram1625_run16 := by decide +kernel

private theorem box17503_11_gram1625_run : box17503_11_gram1624_left.bind (run row17503Orientation.signs 18 0x312021a992769184a97484a174a197817481a251723071a851a8a18791837083817387a1) = box17503_11_gram1625_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x312021a992769184a97484a174a197817481a251723071a851a8a18791837083817387a1 box17503_11_gram1625_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a992769184a97484a174a197817481a251 box17503_11_gram1625_run8_eq (box17503_11_gram1625_run16_eq))

def box17503_11_gram1625 : Tree 11 := .close 18 0x312021a992769184a97484a174a197817481a251723071a851a8a18791837083817387a1
private theorem box17503_11_gram1625_checked : box17503_11_gram1625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1624_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1625_run (by decide +kernel)

private def box17503_11_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1624_right.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a251703175a871a851a870a8a387a08751a487a1))).map Grid.toRows)
private def box17503_11_gram1626_run0 : Option (Grid 11) := box17503_11_gram1626_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run0_eq : (box17503_11_gram1624_right.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a251703175a871a851a870a8a387a08751a487a1)) = box17503_11_gram1626_run0 := by decide +kernel

private def box17503_11_gram1626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run0.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a2517031))).map Grid.toRows)
private def box17503_11_gram1626_run8 : Option (Grid 11) := box17503_11_gram1626_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run8_eq : (box17503_11_gram1626_run0.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a2517031)) = box17503_11_gram1626_run8 := by decide +kernel

private def box17503_11_gram1626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run8.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a251213032859184))).map Grid.toRows)
private def box17503_11_gram1626_run16 : Option (Grid 11) := box17503_11_gram1626_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run16_eq : (box17503_11_gram1626_run8.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a251213032859184)) = box17503_11_gram1626_run16 := by decide +kernel

private def box17503_11_gram1626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run16.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a2512130328591839381))).map Grid.toRows)
private def box17503_11_gram1626_run24 : Option (Grid 11) := box17503_11_gram1626_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run24_eq : (box17503_11_gram1626_run16.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a2512130328591839381)) = box17503_11_gram1626_run24 := by decide +kernel

private def box17503_11_gram1626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run24.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a2853285))).map Grid.toRows)
private def box17503_11_gram1626_run32 : Option (Grid 11) := box17503_11_gram1626_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run32_eq : (box17503_11_gram1626_run24.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a2853285)) = box17503_11_gram1626_run32 := by decide +kernel

private def box17503_11_gram1626_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run32.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a021307296))).map Grid.toRows)
private def box17503_11_gram1626_run40 : Option (Grid 11) := box17503_11_gram1626_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run40_eq : (box17503_11_gram1626_run32.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a021307296)) = box17503_11_gram1626_run40 := by decide +kernel

private def box17503_11_gram1626_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run40.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a02130))).map Grid.toRows)
private def box17503_11_gram1626_run48 : Option (Grid 11) := box17503_11_gram1626_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run48_eq : (box17503_11_gram1626_run40.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a02130)) = box17503_11_gram1626_run48 := by decide +kernel

private def box17503_11_gram1626_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1626_run48.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a9402130))).map Grid.toRows)
private def box17503_11_gram1626_run56 : Option (Grid 11) := box17503_11_gram1626_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1626_run56_eq : (box17503_11_gram1626_run48.bind (run row17503Orientation.signs 8 0x40988094906292a191a0a980a9402130)) = box17503_11_gram1626_run56 := by decide +kernel

private theorem box17503_11_gram1626_run : box17503_11_gram1624_right.bind (run row17503Orientation.signs 64 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a251703175a871a851a870a8a387a08751a487a1) = box17503_11_gram1626_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a251703175a871a851a870a8a387a08751a487a1 box17503_11_gram1626_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a2517031 box17503_11_gram1626_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a251213032859184 box17503_11_gram1626_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a2512130328591839381 box17503_11_gram1626_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a2853285 box17503_11_gram1626_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a021307296 box17503_11_gram1626_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x40988094906292a191a0a980a940213092769076a28532856072725182a02130 box17503_11_gram1626_run48_eq (box17503_11_gram1626_run56_eq)))))))

def box17503_11_gram1626 : Tree 11 := .close 64 0x40988094906292a191a0a980a940213092769076a28532856072725182a021307296a28532859271725182a02130729632859781a251923182a02130a28532859381a94182a0a251213032859183938182a0908491839381a25121303285918484a082a053a8a08740a1a371a251703175a871a851a870a8a387a08751a487a1
private theorem box17503_11_gram1626_checked : box17503_11_gram1626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1624_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1626_run (by decide +kernel)

def box17503_11_gram1624 : Tree 11 := .split 3 0xa28587a3a381 1 10 (112041907122222) box17503_11_gram1625 box17503_11_gram1626
private theorem box17503_11_gram1624_checked : box17503_11_gram1624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1623_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1624_run box17503_11_gram1624_left_eq box17503_11_gram1624_right_eq box17503_11_gram1625_checked box17503_11_gram1626_checked

private def box17503_11_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1623_right.bind (run row17503Orientation.signs 6 0x91839381a38587a3a381a081))).map Grid.toRows)
private def box17503_11_gram1627_run0 : Option (Grid 11) := box17503_11_gram1627_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1627_run0_eq : (box17503_11_gram1623_right.bind (run row17503Orientation.signs 6 0x91839381a38587a3a381a081)) = box17503_11_gram1627_run0 := by decide +kernel

private theorem box17503_11_gram1627_run : box17503_11_gram1623_right.bind (run row17503Orientation.signs 6 0x91839381a38587a3a381a081) = box17503_11_gram1627_run0 :=
  box17503_11_gram1627_run0_eq

private def box17503_11_gram1627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1627_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1627_left : Option (Grid 11) := box17503_11_gram1627_leftRows.map Grid.ofRows
private theorem box17503_11_gram1627_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1627_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1627_left := by decide +kernel

private def box17503_11_gram1627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1627_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1627_right : Option (Grid 11) := box17503_11_gram1627_rightRows.map Grid.ofRows
private theorem box17503_11_gram1627_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1627_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1627_right := by decide +kernel

private def box17503_11_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1627_left.bind (run row17503Orientation.signs 2 0x807387a1))).map Grid.toRows)
private def box17503_11_gram1628_run0 : Option (Grid 11) := box17503_11_gram1628_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1628_run0_eq : (box17503_11_gram1627_left.bind (run row17503Orientation.signs 2 0x807387a1)) = box17503_11_gram1628_run0 := by decide +kernel

private theorem box17503_11_gram1628_run : box17503_11_gram1627_left.bind (run row17503Orientation.signs 2 0x807387a1) = box17503_11_gram1628_run0 :=
  box17503_11_gram1628_run0_eq

def box17503_11_gram1628 : Tree 11 := .close 2 0x807387a1
private theorem box17503_11_gram1628_checked : box17503_11_gram1628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1627_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1628_run (by decide +kernel)

private def box17503_11_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1627_right.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a851a851a4918487a384a140a1a381a041))).map Grid.toRows)
private def box17503_11_gram1629_run0 : Option (Grid 11) := box17503_11_gram1629_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1629_run0_eq : (box17503_11_gram1627_right.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a851a851a4918487a384a140a1a381a041)) = box17503_11_gram1629_run0 := by decide +kernel

private def box17503_11_gram1629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1629_run0.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a8))).map Grid.toRows)
private def box17503_11_gram1629_run8 : Option (Grid 11) := box17503_11_gram1629_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1629_run8_eq : (box17503_11_gram1629_run0.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a8)) = box17503_11_gram1629_run8 := by decide +kernel

private def box17503_11_gram1629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1629_run8.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184a9819781a371a941923184a032707230))).map Grid.toRows)
private def box17503_11_gram1629_run16 : Option (Grid 11) := box17503_11_gram1629_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1629_run16_eq : (box17503_11_gram1629_run8.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184a9819781a371a941923184a032707230)) = box17503_11_gram1629_run16 := by decide +kernel

private def box17503_11_gram1629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1629_run16.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184))).map Grid.toRows)
private def box17503_11_gram1629_run24 : Option (Grid 11) := box17503_11_gram1629_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1629_run24_eq : (box17503_11_gram1629_run16.bind (run row17503Orientation.signs 8 0x93212130321093a82197729692769184)) = box17503_11_gram1629_run24 := by decide +kernel

private theorem box17503_11_gram1629_run : box17503_11_gram1627_right.bind (run row17503Orientation.signs 32 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a851a851a4918487a384a140a1a381a041) = box17503_11_gram1629_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a851a851a4918487a384a140a1a381a041 box17503_11_gram1629_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a8 box17503_11_gram1629_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x93212130321093a82197729692769184a9819781a371a941923184a032707230 box17503_11_gram1629_run16_eq (box17503_11_gram1629_run24_eq)))

def box17503_11_gram1629 : Tree 11 := .close 32 0x93212130321093a82197729692769184a9819781a371a941923184a03270723071a8a0879183708387a19381725175a851a851a4918487a384a140a1a381a041
private theorem box17503_11_gram1629_checked : box17503_11_gram1629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1627_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1629_run (by decide +kernel)

def box17503_11_gram1627 : Tree 11 := .split 6 0x91839381a38587a3a381a081 1 10 (112041907122222) box17503_11_gram1628 box17503_11_gram1629
private theorem box17503_11_gram1627_checked : box17503_11_gram1627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1623_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1627_run box17503_11_gram1627_left_eq box17503_11_gram1627_right_eq box17503_11_gram1628_checked box17503_11_gram1629_checked

def box17503_11_gram1623 : Tree 11 := .split 7 0x9041918484a040a1a081a0838031 8 10 (-12231384150710) box17503_11_gram1624 box17503_11_gram1627
private theorem box17503_11_gram1623_checked : box17503_11_gram1623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1622_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1623_run box17503_11_gram1623_left_eq box17503_11_gram1623_right_eq box17503_11_gram1624_checked box17503_11_gram1627_checked

private def box17503_11_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1622_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031))).map Grid.toRows)
private def box17503_11_gram1630_run0 : Option (Grid 11) := box17503_11_gram1630_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1630_run0_eq : (box17503_11_gram1622_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031)) = box17503_11_gram1630_run0 := by decide +kernel

private theorem box17503_11_gram1630_run : box17503_11_gram1622_right.bind (run row17503Orientation.signs 5 0xa083a381438184318031) = box17503_11_gram1630_run0 :=
  box17503_11_gram1630_run0_eq

private def box17503_11_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1630_run0 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1630_left : Option (Grid 11) := box17503_11_gram1630_leftRows.map Grid.ofRows
private theorem box17503_11_gram1630_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1630_run0 0 0 8 10 (-12231384150710) false = box17503_11_gram1630_left := by decide +kernel

private def box17503_11_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1630_run0 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1630_right : Option (Grid 11) := box17503_11_gram1630_rightRows.map Grid.ofRows
private theorem box17503_11_gram1630_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1630_run0 0 0 8 10 (-12231384150710) true = box17503_11_gram1630_right := by decide +kernel

private def box17503_11_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1630_left.bind (run row17503Orientation.signs 2 0x51a8a285))).map Grid.toRows)
private def box17503_11_gram1631_run0 : Option (Grid 11) := box17503_11_gram1631_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1631_run0_eq : (box17503_11_gram1630_left.bind (run row17503Orientation.signs 2 0x51a8a285)) = box17503_11_gram1631_run0 := by decide +kernel

private theorem box17503_11_gram1631_run : box17503_11_gram1630_left.bind (run row17503Orientation.signs 2 0x51a8a285) = box17503_11_gram1631_run0 :=
  box17503_11_gram1631_run0_eq

private def box17503_11_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1631_run0 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1631_left : Option (Grid 11) := box17503_11_gram1631_leftRows.map Grid.ofRows
private theorem box17503_11_gram1631_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1631_run0 0 0 1 10 (112041907122222) false = box17503_11_gram1631_left := by decide +kernel

private def box17503_11_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1631_run0 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1631_right : Option (Grid 11) := box17503_11_gram1631_rightRows.map Grid.ofRows
private theorem box17503_11_gram1631_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1631_run0 0 0 1 10 (112041907122222) true = box17503_11_gram1631_right := by decide +kernel

private def box17503_11_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1631_left.bind (run row17503Orientation.signs 8 0x918393819183938191839381725175a8a0879183708387a187a5918475a184a1))).map Grid.toRows)
private def box17503_11_gram1632_run0 : Option (Grid 11) := box17503_11_gram1632_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1632_run0_eq : (box17503_11_gram1631_left.bind (run row17503Orientation.signs 8 0x918393819183938191839381725175a8a0879183708387a187a5918475a184a1)) = box17503_11_gram1632_run0 := by decide +kernel

private def box17503_11_gram1632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1632_run0.bind (run row17503Orientation.signs 8 0x918393819183938191839381725175a8))).map Grid.toRows)
private def box17503_11_gram1632_run8 : Option (Grid 11) := box17503_11_gram1632_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1632_run8_eq : (box17503_11_gram1632_run0.bind (run row17503Orientation.signs 8 0x918393819183938191839381725175a8)) = box17503_11_gram1632_run8 := by decide +kernel

private theorem box17503_11_gram1632_run : box17503_11_gram1631_left.bind (run row17503Orientation.signs 16 0x918393819183938191839381725175a8a0879183708387a187a5918475a184a1) = box17503_11_gram1632_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x918393819183938191839381725175a8a0879183708387a187a5918475a184a1 box17503_11_gram1632_run0_eq (box17503_11_gram1632_run8_eq)

private def box17503_11_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1632_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1632_left : Option (Grid 11) := box17503_11_gram1632_leftRows.map Grid.ofRows
private theorem box17503_11_gram1632_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1632_run8 0 0 1 8 (187267179800668) false = box17503_11_gram1632_left := by decide +kernel

private def box17503_11_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1632_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1632_right : Option (Grid 11) := box17503_11_gram1632_rightRows.map Grid.ofRows
private theorem box17503_11_gram1632_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1632_run8 0 0 1 8 (187267179800668) true = box17503_11_gram1632_right := by decide +kernel

private def box17503_11_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1632_left.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183708387a184a140a19381a081a9418031))).map Grid.toRows)
private def box17503_11_gram1633_run0 : Option (Grid 11) := box17503_11_gram1633_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1633_run0_eq : (box17503_11_gram1632_left.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183708387a184a140a19381a081a9418031)) = box17503_11_gram1633_run0 := by decide +kernel

private def box17503_11_gram1633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1633_run0.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183))).map Grid.toRows)
private def box17503_11_gram1633_run8 : Option (Grid 11) := box17503_11_gram1633_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1633_run8_eq : (box17503_11_gram1633_run0.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183)) = box17503_11_gram1633_run8 := by decide +kernel

private def box17503_11_gram1633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1633_run8.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270))).map Grid.toRows)
private def box17503_11_gram1633_run16 : Option (Grid 11) := box17503_11_gram1633_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1633_run16_eq : (box17503_11_gram1633_run8.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270)) = box17503_11_gram1633_run16 := by decide +kernel

private def box17503_11_gram1633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1633_run16.bind (run row17503Orientation.signs 3 0x923121303210))).map Grid.toRows)
private def box17503_11_gram1633_run24 : Option (Grid 11) := box17503_11_gram1633_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1633_run24_eq : (box17503_11_gram1633_run16.bind (run row17503Orientation.signs 3 0x923121303210)) = box17503_11_gram1633_run24 := by decide +kernel

private theorem box17503_11_gram1633_run : box17503_11_gram1632_left.bind (run row17503Orientation.signs 27 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183708387a184a140a19381a081a9418031) = box17503_11_gram1633_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183708387a184a140a19381a081a9418031 box17503_11_gram1633_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183 box17503_11_gram1633_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x92312130321021977296927691849781923184a03270 box17503_11_gram1633_run16_eq (box17503_11_gram1633_run24_eq)))

def box17503_11_gram1633 : Tree 11 := .close 27 0x92312130321021977296927691849781923184a03270723093a871a870a8a387a08791849183708387a184a140a19381a081a9418031
private theorem box17503_11_gram1633_checked : box17503_11_gram1633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1632_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1633_run (by decide +kernel)

private def box17503_11_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1632_right.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184918384a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_11_gram1634_run0 : Option (Grid 11) := box17503_11_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run0_eq : (box17503_11_gram1632_right.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184918384a1a38193814381a081a9418031)) = box17503_11_gram1634_run0 := by decide +kernel

private def box17503_11_gram1634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184))).map Grid.toRows)
private def box17503_11_gram1634_run8 : Option (Grid 11) := box17503_11_gram1634_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run8_eq : (box17503_11_gram1634_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184)) = box17503_11_gram1634_run8 := by decide +kernel

private def box17503_11_gram1634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a941))).map Grid.toRows)
private def box17503_11_gram1634_run16 : Option (Grid 11) := box17503_11_gram1634_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run16_eq : (box17503_11_gram1634_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a941)) = box17503_11_gram1634_run16 := by decide +kernel

private def box17503_11_gram1634_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run16.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8))).map Grid.toRows)
private def box17503_11_gram1634_run24 : Option (Grid 11) := box17503_11_gram1634_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run24_eq : (box17503_11_gram1634_run16.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8)) = box17503_11_gram1634_run24 := by decide +kernel

private def box17503_11_gram1634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run24.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a8))).map Grid.toRows)
private def box17503_11_gram1634_run32 : Option (Grid 11) := box17503_11_gram1634_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run32_eq : (box17503_11_gram1634_run24.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a8)) = box17503_11_gram1634_run32 := by decide +kernel

private def box17503_11_gram1634_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run32.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697))).map Grid.toRows)
private def box17503_11_gram1634_run40 : Option (Grid 11) := box17503_11_gram1634_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run40_eq : (box17503_11_gram1634_run32.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697)) = box17503_11_gram1634_run40 := by decide +kernel

private def box17503_11_gram1634_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run40.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a8))).map Grid.toRows)
private def box17503_11_gram1634_run48 : Option (Grid 11) := box17503_11_gram1634_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run48_eq : (box17503_11_gram1634_run40.bind (run row17503Orientation.signs 8 0x906292a1a251a94121a0a29091802150a94060a991a8)) = box17503_11_gram1634_run48 := by decide +kernel

private def box17503_11_gram1634_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1634_run48.bind (run row17503Orientation.signs 3 0x906292a1a251))).map Grid.toRows)
private def box17503_11_gram1634_run56 : Option (Grid 11) := box17503_11_gram1634_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1634_run56_eq : (box17503_11_gram1634_run48.bind (run row17503Orientation.signs 3 0x906292a1a251)) = box17503_11_gram1634_run56 := by decide +kernel

private theorem box17503_11_gram1634_run : box17503_11_gram1632_right.bind (run row17503Orientation.signs 59 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184918384a1a38193814381a081a9418031) = box17503_11_gram1634_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184918384a1a38193814381a081a9418031 box17503_11_gram1634_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184 box17503_11_gram1634_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a941 box17503_11_gram1634_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8 box17503_11_gram1634_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a8 box17503_11_gram1634_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697 box17503_11_gram1634_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x906292a1a251a94121a0a29091802150a94060a991a8 box17503_11_gram1634_run48_eq (box17503_11_gram1634_run56_eq)))))))

def box17503_11_gram1634 : Tree 11 := .close 59 0x906292a1a251a94121a0a29091802150a94060a991a890a850a8a0984098927690766072a697729692a1a251a9419031213097a891a832549183a9814251a941213093a891a8325491834251a94193a8918354a1a9414031a38093a853a851a870a843989184918384a1a38193814381a081a9418031
private theorem box17503_11_gram1634_checked : box17503_11_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1632_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1634_run (by decide +kernel)

def box17503_11_gram1632 : Tree 11 := .split 16 0x918393819183938191839381725175a8a0879183708387a187a5918475a184a1 1 8 (187267179800668) box17503_11_gram1633 box17503_11_gram1634
private theorem box17503_11_gram1632_checked : box17503_11_gram1632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1631_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1632_run box17503_11_gram1632_left_eq box17503_11_gram1632_right_eq box17503_11_gram1633_checked box17503_11_gram1634_checked

private def box17503_11_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1631_right.bind (run row17503Orientation.signs 8 0x91839381918387a1938187a5918375a1745151a4918484a154a1))).map Grid.toRows)
private def box17503_11_gram1635_run0 : Option (Grid 11) := box17503_11_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1635_run0_eq : (box17503_11_gram1631_right.bind (run row17503Orientation.signs 8 0x91839381918387a1938187a5918375a1745151a4918484a154a1)) = box17503_11_gram1635_run0 := by decide +kernel

private def box17503_11_gram1635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1635_run0.bind (run row17503Orientation.signs 5 0x91839381918387a19381))).map Grid.toRows)
private def box17503_11_gram1635_run8 : Option (Grid 11) := box17503_11_gram1635_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1635_run8_eq : (box17503_11_gram1635_run0.bind (run row17503Orientation.signs 5 0x91839381918387a19381)) = box17503_11_gram1635_run8 := by decide +kernel

private theorem box17503_11_gram1635_run : box17503_11_gram1631_right.bind (run row17503Orientation.signs 13 0x91839381918387a1938187a5918375a1745151a4918484a154a1) = box17503_11_gram1635_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91839381918387a1938187a5918375a1745151a4918484a154a1 box17503_11_gram1635_run0_eq (box17503_11_gram1635_run8_eq)

private def box17503_11_gram1635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1635_run8 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1635_left : Option (Grid 11) := box17503_11_gram1635_leftRows.map Grid.ofRows
private theorem box17503_11_gram1635_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1635_run8 0 0 1 8 (187267179800668) false = box17503_11_gram1635_left := by decide +kernel

private def box17503_11_gram1635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1635_run8 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1635_right : Option (Grid 11) := box17503_11_gram1635_rightRows.map Grid.ofRows
private theorem box17503_11_gram1635_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1635_run8 0 0 1 8 (187267179800668) true = box17503_11_gram1635_right := by decide +kernel

private def box17503_11_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1635_left.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a0879184918387a184a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_11_gram1636_run0 : Option (Grid 11) := box17503_11_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run0_eq : (box17503_11_gram1635_left.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a0879184918387a184a1a38193814381a081a9418031)) = box17503_11_gram1636_run0 := by decide +kernel

private def box17503_11_gram1636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run0.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a08791849183))).map Grid.toRows)
private def box17503_11_gram1636_run8 : Option (Grid 11) := box17503_11_gram1636_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run8_eq : (box17503_11_gram1636_run0.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a08791849183)) = box17503_11_gram1636_run8 := by decide +kernel

private def box17503_11_gram1636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run8.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a8))).map Grid.toRows)
private def box17503_11_gram1636_run16 : Option (Grid 11) := box17503_11_gram1636_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run16_eq : (box17503_11_gram1636_run8.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a8)) = box17503_11_gram1636_run16 := by decide +kernel

private def box17503_11_gram1636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run16.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a981))).map Grid.toRows)
private def box17503_11_gram1636_run24 : Option (Grid 11) := box17503_11_gram1636_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run24_eq : (box17503_11_gram1636_run16.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a981)) = box17503_11_gram1636_run24 := by decide +kernel

private def box17503_11_gram1636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run24.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183))).map Grid.toRows)
private def box17503_11_gram1636_run32 : Option (Grid 11) := box17503_11_gram1636_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run32_eq : (box17503_11_gram1636_run24.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183)) = box17503_11_gram1636_run32 := by decide +kernel

private def box17503_11_gram1636_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run32.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183))).map Grid.toRows)
private def box17503_11_gram1636_run40 : Option (Grid 11) := box17503_11_gram1636_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run40_eq : (box17503_11_gram1636_run32.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183)) = box17503_11_gram1636_run40 := by decide +kernel

private def box17503_11_gram1636_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run40.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a981))).map Grid.toRows)
private def box17503_11_gram1636_run48 : Option (Grid 11) := box17503_11_gram1636_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run48_eq : (box17503_11_gram1636_run40.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a981)) = box17503_11_gram1636_run48 := by decide +kernel

private def box17503_11_gram1636_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run48.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981))).map Grid.toRows)
private def box17503_11_gram1636_run56 : Option (Grid 11) := box17503_11_gram1636_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run56_eq : (box17503_11_gram1636_run48.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981)) = box17503_11_gram1636_run56 := by decide +kernel

private def box17503_11_gram1636_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run56.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a87296907691836072))).map Grid.toRows)
private def box17503_11_gram1636_run64 : Option (Grid 11) := box17503_11_gram1636_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run64_eq : (box17503_11_gram1636_run56.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a87296907691836072)) = box17503_11_gram1636_run64 := by decide +kernel

private def box17503_11_gram1636_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run64.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a4))).map Grid.toRows)
private def box17503_11_gram1636_run72 : Option (Grid 11) := box17503_11_gram1636_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run72_eq : (box17503_11_gram1636_run64.bind (run row17503Orientation.signs 8 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a4)) = box17503_11_gram1636_run72 := by decide +kernel

private def box17503_11_gram1636_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1636_run72.bind (run row17503Orientation.signs 7 0xa098a094906292a140a1a941a041))).map Grid.toRows)
private def box17503_11_gram1636_run80 : Option (Grid 11) := box17503_11_gram1636_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1636_run80_eq : (box17503_11_gram1636_run72.bind (run row17503Orientation.signs 7 0xa098a094906292a140a1a941a041)) = box17503_11_gram1636_run80 := by decide +kernel

private theorem box17503_11_gram1636_run : box17503_11_gram1635_left.bind (run row17503Orientation.signs 87 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a0879184918387a184a1a38193814381a081a9418031) = box17503_11_gram1636_run80 :=
  run_from_eq row17503Orientation.signs 8 79 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a0879184918387a184a1a38193814381a081a9418031 box17503_11_gram1636_run0_eq (run_from_eq row17503Orientation.signs 8 71 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a08791849183 box17503_11_gram1636_run8_eq (run_from_eq row17503Orientation.signs 8 63 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a8 box17503_11_gram1636_run16_eq (run_from_eq row17503Orientation.signs 8 55 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a981 box17503_11_gram1636_run24_eq (run_from_eq row17503Orientation.signs 8 47 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183 box17503_11_gram1636_run32_eq (run_from_eq row17503Orientation.signs 8 39 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183 box17503_11_gram1636_run40_eq (run_from_eq row17503Orientation.signs 8 31 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a981 box17503_11_gram1636_run48_eq (run_from_eq row17503Orientation.signs 8 23 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981 box17503_11_gram1636_run56_eq (run_from_eq row17503Orientation.signs 8 15 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a87296907691836072 box17503_11_gram1636_run64_eq (run_from_eq row17503Orientation.signs 8 7 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a4 box17503_11_gram1636_run72_eq (box17503_11_gram1636_run80_eq))))))))))

def box17503_11_gram1636 : Tree 11 := .close 87 0xa098a094906292a140a1a941a041a290a980918090a84098907697a491a46072a941a98091a872969076918360729271a94197a893a891a8729692a1a981a251a941213097a891a832549183a9814251a9419031213093a891a832549183a9814251a941213093a891a832549183a9814251a941213093a832549183a9814251a94193a8918374a154a1a94193a853a871a851a870a84398a0879184918387a184a1a38193814381a081a9418031
private theorem box17503_11_gram1636_checked : box17503_11_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1635_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1636_run (by decide +kernel)

private def box17503_11_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1635_right.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184918384a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_11_gram1637_run0 : Option (Grid 11) := box17503_11_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1637_run0_eq : (box17503_11_gram1635_right.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184918384a1a38193814381a081a9418031)) = box17503_11_gram1637_run0 := by decide +kernel

private def box17503_11_gram1637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_run0.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184))).map Grid.toRows)
private def box17503_11_gram1637_run8 : Option (Grid 11) := box17503_11_gram1637_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1637_run8_eq : (box17503_11_gram1637_run0.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184)) = box17503_11_gram1637_run8 := by decide +kernel

private def box17503_11_gram1637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_run8.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183))).map Grid.toRows)
private def box17503_11_gram1637_run16 : Option (Grid 11) := box17503_11_gram1637_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1637_run16_eq : (box17503_11_gram1637_run8.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183)) = box17503_11_gram1637_run16 := by decide +kernel

private def box17503_11_gram1637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_run16.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381))).map Grid.toRows)
private def box17503_11_gram1637_run24 : Option (Grid 11) := box17503_11_gram1637_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1637_run24_eq : (box17503_11_gram1637_run16.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381)) = box17503_11_gram1637_run24 := by decide +kernel

private def box17503_11_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_run24.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8))).map Grid.toRows)
private def box17503_11_gram1637_run32 : Option (Grid 11) := box17503_11_gram1637_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1637_run32_eq : (box17503_11_gram1637_run24.bind (run row17503Orientation.signs 8 0x97a893a891a8849391834381a94193a891a8)) = box17503_11_gram1637_run32 := by decide +kernel

private def box17503_11_gram1637_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_run32.bind (run row17503Orientation.signs 1 0x97a8))).map Grid.toRows)
private def box17503_11_gram1637_run40 : Option (Grid 11) := box17503_11_gram1637_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1637_run40_eq : (box17503_11_gram1637_run32.bind (run row17503Orientation.signs 1 0x97a8)) = box17503_11_gram1637_run40 := by decide +kernel

private theorem box17503_11_gram1637_run : box17503_11_gram1635_right.bind (run row17503Orientation.signs 41 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184918384a1a38193814381a081a9418031) = box17503_11_gram1637_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184918384a1a38193814381a081a9418031 box17503_11_gram1637_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184 box17503_11_gram1637_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183 box17503_11_gram1637_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381 box17503_11_gram1637_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x97a893a891a8849391834381a94193a891a8 box17503_11_gram1637_run32_eq (box17503_11_gram1637_run40_eq)))))

private def box17503_11_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1637_run40 0 0 1 10 (118280064807941) false).map Grid.toRows)
private def box17503_11_gram1637_left : Option (Grid 11) := box17503_11_gram1637_leftRows.map Grid.ofRows
private theorem box17503_11_gram1637_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1637_run40 0 0 1 10 (118280064807941) false = box17503_11_gram1637_left := by decide +kernel

private def box17503_11_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1637_run40 0 0 1 10 (118280064807941) true).map Grid.toRows)
private def box17503_11_gram1637_right : Option (Grid 11) := box17503_11_gram1637_rightRows.map Grid.ofRows
private theorem box17503_11_gram1637_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1637_run40 0 0 1 10 (118280064807941) true = box17503_11_gram1637_right := by decide +kernel

private def box17503_11_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_left.bind (run row17503Orientation.signs 8 0x906292a1a29060a991a890a8a69790766072a941903197a891a870a8729687a192a1a981a081a251a941))).map Grid.toRows)
private def box17503_11_gram1638_run0 : Option (Grid 11) := box17503_11_gram1638_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1638_run0_eq : (box17503_11_gram1637_left.bind (run row17503Orientation.signs 8 0x906292a1a29060a991a890a8a69790766072a941903197a891a870a8729687a192a1a981a081a251a941)) = box17503_11_gram1638_run0 := by decide +kernel

private def box17503_11_gram1638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1638_run0.bind (run row17503Orientation.signs 8 0x906292a1a29060a991a890a8a69790766072a941903197a891a8))).map Grid.toRows)
private def box17503_11_gram1638_run8 : Option (Grid 11) := box17503_11_gram1638_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1638_run8_eq : (box17503_11_gram1638_run0.bind (run row17503Orientation.signs 8 0x906292a1a29060a991a890a8a69790766072a941903197a891a8)) = box17503_11_gram1638_run8 := by decide +kernel

private def box17503_11_gram1638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1638_run8.bind (run row17503Orientation.signs 5 0x906292a1a29060a991a8))).map Grid.toRows)
private def box17503_11_gram1638_run16 : Option (Grid 11) := box17503_11_gram1638_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1638_run16_eq : (box17503_11_gram1638_run8.bind (run row17503Orientation.signs 5 0x906292a1a29060a991a8)) = box17503_11_gram1638_run16 := by decide +kernel

private theorem box17503_11_gram1638_run : box17503_11_gram1637_left.bind (run row17503Orientation.signs 21 0x906292a1a29060a991a890a8a69790766072a941903197a891a870a8729687a192a1a981a081a251a941) = box17503_11_gram1638_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x906292a1a29060a991a890a8a69790766072a941903197a891a870a8729687a192a1a981a081a251a941 box17503_11_gram1638_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x906292a1a29060a991a890a8a69790766072a941903197a891a8 box17503_11_gram1638_run8_eq (box17503_11_gram1638_run16_eq))

def box17503_11_gram1638 : Tree 11 := .close 21 0x906292a1a29060a991a890a8a69790766072a941903197a891a870a8729687a192a1a981a081a251a941
private theorem box17503_11_gram1638_checked : box17503_11_gram1638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1637_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1638_run (by decide +kernel)

private def box17503_11_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1637_right.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a8439851a48493918384a154a1a3814381a941))).map Grid.toRows)
private def box17503_11_gram1639_run0 : Option (Grid 11) := box17503_11_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1639_run0_eq : (box17503_11_gram1637_right.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a8439851a48493918384a154a1a3814381a941)) = box17503_11_gram1639_run0 := by decide +kernel

private def box17503_11_gram1639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1639_run0.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a84398))).map Grid.toRows)
private def box17503_11_gram1639_run8 : Option (Grid 11) := box17503_11_gram1639_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1639_run8_eq : (box17503_11_gram1639_run0.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a84398)) = box17503_11_gram1639_run8 := by decide +kernel

private def box17503_11_gram1639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1639_run8.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a941))).map Grid.toRows)
private def box17503_11_gram1639_run16 : Option (Grid 11) := box17503_11_gram1639_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1639_run16_eq : (box17503_11_gram1639_run8.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a941)) = box17503_11_gram1639_run16 := by decide +kernel

private def box17503_11_gram1639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1639_run16.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254))).map Grid.toRows)
private def box17503_11_gram1639_run24 : Option (Grid 11) := box17503_11_gram1639_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1639_run24_eq : (box17503_11_gram1639_run16.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254)) = box17503_11_gram1639_run24 := by decide +kernel

private def box17503_11_gram1639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1639_run24.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251))).map Grid.toRows)
private def box17503_11_gram1639_run32 : Option (Grid 11) := box17503_11_gram1639_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1639_run32_eq : (box17503_11_gram1639_run24.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a872969183607292a1a271a251)) = box17503_11_gram1639_run32 := by decide +kernel

private def box17503_11_gram1639_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1639_run32.bind (run row17503Orientation.signs 6 0x906292a1a271a251a9412130))).map Grid.toRows)
private def box17503_11_gram1639_run40 : Option (Grid 11) := box17503_11_gram1639_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1639_run40_eq : (box17503_11_gram1639_run32.bind (run row17503Orientation.signs 6 0x906292a1a271a251a9412130)) = box17503_11_gram1639_run40 := by decide +kernel

private theorem box17503_11_gram1639_run : box17503_11_gram1637_right.bind (run row17503Orientation.signs 46 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a8439851a48493918384a154a1a3814381a941) = box17503_11_gram1639_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a8439851a48493918384a154a1a3814381a941 box17503_11_gram1639_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a84398 box17503_11_gram1639_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a941 box17503_11_gram1639_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254 box17503_11_gram1639_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x906292a1a271a251a941213091a890a872969183607292a1a271a251 box17503_11_gram1639_run32_eq (box17503_11_gram1639_run40_eq)))))

def box17503_11_gram1639 : Tree 11 := .close 46 0x906292a1a271a251a941213091a890a872969183607292a1a271a251a9413240213097a893a891a872963254918354a192a1a3914381a2514251a9419031403197a893a853a891a851a8439851a48493918384a154a1a3814381a941
private theorem box17503_11_gram1639_checked : box17503_11_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1637_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1639_run (by decide +kernel)

def box17503_11_gram1637 : Tree 11 := .split 41 0x97a893a891a8849391834381a94193a891a8849391834381a94193a891a884934381a9418493918393a891a8a94191a89183a94193a89183a94193a851a870a89184918384a1a38193814381a081a9418031 1 10 (118280064807941) box17503_11_gram1638 box17503_11_gram1639
private theorem box17503_11_gram1637_checked : box17503_11_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1635_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1637_run box17503_11_gram1637_left_eq box17503_11_gram1637_right_eq box17503_11_gram1638_checked box17503_11_gram1639_checked

def box17503_11_gram1635 : Tree 11 := .split 13 0x91839381918387a1938187a5918375a1745151a4918484a154a1 1 8 (187267179800668) box17503_11_gram1636 box17503_11_gram1637
private theorem box17503_11_gram1635_checked : box17503_11_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1631_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1635_run box17503_11_gram1635_left_eq box17503_11_gram1635_right_eq box17503_11_gram1636_checked box17503_11_gram1637_checked

def box17503_11_gram1631 : Tree 11 := .split 2 0x51a8a285 1 10 (112041907122222) box17503_11_gram1632 box17503_11_gram1635
private theorem box17503_11_gram1631_checked : box17503_11_gram1631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1630_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1631_run box17503_11_gram1631_left_eq box17503_11_gram1631_right_eq box17503_11_gram1632_checked box17503_11_gram1635_checked

private def box17503_11_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1630_right.bind (run row17503Orientation.signs 8 0x9183938187a5918375a19381903151a850a89184918384a1a081))).map Grid.toRows)
private def box17503_11_gram1640_run0 : Option (Grid 11) := box17503_11_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1640_run0_eq : (box17503_11_gram1630_right.bind (run row17503Orientation.signs 8 0x9183938187a5918375a19381903151a850a89184918384a1a081)) = box17503_11_gram1640_run0 := by decide +kernel

private def box17503_11_gram1640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1640_run0.bind (run row17503Orientation.signs 5 0x9183938187a5918375a1))).map Grid.toRows)
private def box17503_11_gram1640_run8 : Option (Grid 11) := box17503_11_gram1640_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1640_run8_eq : (box17503_11_gram1640_run0.bind (run row17503Orientation.signs 5 0x9183938187a5918375a1)) = box17503_11_gram1640_run8 := by decide +kernel

private theorem box17503_11_gram1640_run : box17503_11_gram1630_right.bind (run row17503Orientation.signs 13 0x9183938187a5918375a19381903151a850a89184918384a1a081) = box17503_11_gram1640_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9183938187a5918375a19381903151a850a89184918384a1a081 box17503_11_gram1640_run0_eq (box17503_11_gram1640_run8_eq)

private def box17503_11_gram1640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1640_run8 0 0 1 10 (112041907122222) false).map Grid.toRows)
private def box17503_11_gram1640_left : Option (Grid 11) := box17503_11_gram1640_leftRows.map Grid.ofRows
private theorem box17503_11_gram1640_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1640_run8 0 0 1 10 (112041907122222) false = box17503_11_gram1640_left := by decide +kernel

private def box17503_11_gram1640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1640_run8 0 0 1 10 (112041907122222) true).map Grid.toRows)
private def box17503_11_gram1640_right : Option (Grid 11) := box17503_11_gram1640_rightRows.map Grid.ofRows
private theorem box17503_11_gram1640_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1640_run8 0 0 1 10 (112041907122222) true = box17503_11_gram1640_right := by decide +kernel

private def box17503_11_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1640_left.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a871a84398a3879184708387a184a1a941))).map Grid.toRows)
private def box17503_11_gram1641_run0 : Option (Grid 11) := box17503_11_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1641_run0_eq : (box17503_11_gram1640_left.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a871a84398a3879184708387a184a1a941)) = box17503_11_gram1641_run0 := by decide +kernel

private def box17503_11_gram1641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1641_run0.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a8))).map Grid.toRows)
private def box17503_11_gram1641_run8 : Option (Grid 11) := box17503_11_gram1641_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1641_run8_eq : (box17503_11_gram1641_run0.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a8)) = box17503_11_gram1641_run8 := by decide +kernel

private def box17503_11_gram1641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1641_run8.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a983))).map Grid.toRows)
private def box17503_11_gram1641_run16 : Option (Grid 11) := box17503_11_gram1641_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1641_run16_eq : (box17503_11_gram1641_run8.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a983)) = box17503_11_gram1641_run16 := by decide +kernel

private def box17503_11_gram1641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1641_run16.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a250))).map Grid.toRows)
private def box17503_11_gram1641_run24 : Option (Grid 11) := box17503_11_gram1641_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1641_run24_eq : (box17503_11_gram1641_run16.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a250)) = box17503_11_gram1641_run24 := by decide +kernel

private def box17503_11_gram1641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1641_run24.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a82197))).map Grid.toRows)
private def box17503_11_gram1641_run32 : Option (Grid 11) := box17503_11_gram1641_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1641_run32_eq : (box17503_11_gram1641_run24.bind (run row17503Orientation.signs 8 0x90626032329192319321213093a891a890a82197)) = box17503_11_gram1641_run32 := by decide +kernel

private def box17503_11_gram1641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1641_run32.bind (run row17503Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box17503_11_gram1641_run40 : Option (Grid 11) := box17503_11_gram1641_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1641_run40_eq : (box17503_11_gram1641_run32.bind (run row17503Orientation.signs 2 0x90626032)) = box17503_11_gram1641_run40 := by decide +kernel

private theorem box17503_11_gram1641_run : box17503_11_gram1640_left.bind (run row17503Orientation.signs 42 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a871a84398a3879184708387a184a1a941) = box17503_11_gram1641_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a871a84398a3879184708387a184a1a941 box17503_11_gram1641_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a8 box17503_11_gram1641_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a983 box17503_11_gram1641_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a250 box17503_11_gram1641_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x90626032329192319321213093a891a890a82197 box17503_11_gram1641_run32_eq (box17503_11_gram1641_run40_eq)))))

def box17503_11_gram1641 : Tree 11 := .close 42 0x90626032329192319321213093a891a890a821977296927632a59184a941923184a0a2507230213097a853a850a8a08732a5a98397839183a371a9417031403193a853a871a84398a3879184708387a184a1a941
private theorem box17503_11_gram1641_checked : box17503_11_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1640_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1641_run (by decide +kernel)

private def box17503_11_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1640_right.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a84398a08751a461949184708387a184a1))).map Grid.toRows)
private def box17503_11_gram1642_run0 : Option (Grid 11) := box17503_11_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1642_run0_eq : (box17503_11_gram1640_right.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a84398a08751a461949184708387a184a1)) = box17503_11_gram1642_run0 := by decide +kernel

private def box17503_11_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_run0.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a8))).map Grid.toRows)
private def box17503_11_gram1642_run8 : Option (Grid 11) := box17503_11_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1642_run8_eq : (box17503_11_gram1642_run0.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a8)) = box17503_11_gram1642_run8 := by decide +kernel

private def box17503_11_gram1642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_run8.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a1))).map Grid.toRows)
private def box17503_11_gram1642_run16 : Option (Grid 11) := box17503_11_gram1642_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1642_run16_eq : (box17503_11_gram1642_run8.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a1)) = box17503_11_gram1642_run16 := by decide +kernel

private def box17503_11_gram1642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_run16.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a8))).map Grid.toRows)
private def box17503_11_gram1642_run24 : Option (Grid 11) := box17503_11_gram1642_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1642_run24_eq : (box17503_11_gram1642_run16.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a8)) = box17503_11_gram1642_run24 := by decide +kernel

private def box17503_11_gram1642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_run24.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571))).map Grid.toRows)
private def box17503_11_gram1642_run32 : Option (Grid 11) := box17503_11_gram1642_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1642_run32_eq : (box17503_11_gram1642_run24.bind (run row17503Orientation.signs 8 0x93a891a861949183a941645093a891a891836571)) = box17503_11_gram1642_run32 := by decide +kernel

private def box17503_11_gram1642_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_run32.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_11_gram1642_run40 : Option (Grid 11) := box17503_11_gram1642_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1642_run40_eq : (box17503_11_gram1642_run32.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_11_gram1642_run40 := by decide +kernel

private theorem box17503_11_gram1642_run : box17503_11_gram1640_right.bind (run row17503Orientation.signs 42 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a84398a08751a461949184708387a184a1) = box17503_11_gram1642_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a84398a08751a461949184708387a184a1 box17503_11_gram1642_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a8 box17503_11_gram1642_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a1 box17503_11_gram1642_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a8 box17503_11_gram1642_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a861949183a941645093a891a891836571 box17503_11_gram1642_run32_eq (box17503_11_gram1642_run40_eq)))))

private def box17503_11_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1642_run40 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1642_left : Option (Grid 11) := box17503_11_gram1642_leftRows.map Grid.ofRows
private theorem box17503_11_gram1642_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1642_run40 0 0 1 8 (187267179800668) false = box17503_11_gram1642_left := by decide +kernel

private def box17503_11_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1642_run40 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1642_right : Option (Grid 11) := box17503_11_gram1642_rightRows.map Grid.ofRows
private theorem box17503_11_gram1642_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1642_run40 0 0 1 8 (187267179800668) true = box17503_11_gram1642_right := by decide +kernel

private def box17503_11_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_left.bind (run row17503Orientation.signs 8 0x4098907660546571403154a097a871a870a850a84398a08787a184a14381a08140818031))).map Grid.toRows)
private def box17503_11_gram1643_run0 : Option (Grid 11) := box17503_11_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1643_run0_eq : (box17503_11_gram1642_left.bind (run row17503Orientation.signs 8 0x4098907660546571403154a097a871a870a850a84398a08787a184a14381a08140818031)) = box17503_11_gram1643_run0 := by decide +kernel

private def box17503_11_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1643_run0.bind (run row17503Orientation.signs 8 0x4098907660546571403154a097a871a870a850a8))).map Grid.toRows)
private def box17503_11_gram1643_run8 : Option (Grid 11) := box17503_11_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1643_run8_eq : (box17503_11_gram1643_run0.bind (run row17503Orientation.signs 8 0x4098907660546571403154a097a871a870a850a8)) = box17503_11_gram1643_run8 := by decide +kernel

private def box17503_11_gram1643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1643_run8.bind (run row17503Orientation.signs 2 0x40989076))).map Grid.toRows)
private def box17503_11_gram1643_run16 : Option (Grid 11) := box17503_11_gram1643_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1643_run16_eq : (box17503_11_gram1643_run8.bind (run row17503Orientation.signs 2 0x40989076)) = box17503_11_gram1643_run16 := by decide +kernel

private theorem box17503_11_gram1643_run : box17503_11_gram1642_left.bind (run row17503Orientation.signs 18 0x4098907660546571403154a097a871a870a850a84398a08787a184a14381a08140818031) = box17503_11_gram1643_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098907660546571403154a097a871a870a850a84398a08787a184a14381a08140818031 box17503_11_gram1643_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098907660546571403154a097a871a870a850a8 box17503_11_gram1643_run8_eq (box17503_11_gram1643_run16_eq))

def box17503_11_gram1643 : Tree 11 := .close 18 0x4098907660546571403154a097a871a870a850a84398a08787a184a14381a08140818031
private theorem box17503_11_gram1643_checked : box17503_11_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1642_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1643_run (by decide +kernel)

private def box17503_11_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1642_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a84398918384a140a1a3814381a0816571a9418031))).map Grid.toRows)
private def box17503_11_gram1644_run0 : Option (Grid 11) := box17503_11_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1644_run0_eq : (box17503_11_gram1642_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a84398918384a140a1a3814381a0816571a9418031)) = box17503_11_gram1644_run0 := by decide +kernel

private def box17503_11_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1644_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a843989183))).map Grid.toRows)
private def box17503_11_gram1644_run8 : Option (Grid 11) := box17503_11_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1644_run8_eq : (box17503_11_gram1644_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a843989183)) = box17503_11_gram1644_run8 := by decide +kernel

private def box17503_11_gram1644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1644_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6978694325454a14251a9414031))).map Grid.toRows)
private def box17503_11_gram1644_run16 : Option (Grid 11) := box17503_11_gram1644_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1644_run16_eq : (box17503_11_gram1644_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a8a6978694325454a14251a9414031)) = box17503_11_gram1644_run16 := by decide +kernel

private def box17503_11_gram1644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1644_run16.bind (run row17503Orientation.signs 6 0x906292313240213091a890a8))).map Grid.toRows)
private def box17503_11_gram1644_run24 : Option (Grid 11) := box17503_11_gram1644_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1644_run24_eq : (box17503_11_gram1644_run16.bind (run row17503Orientation.signs 6 0x906292313240213091a890a8)) = box17503_11_gram1644_run24 := by decide +kernel

private theorem box17503_11_gram1644_run : box17503_11_gram1642_right.bind (run row17503Orientation.signs 30 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a84398918384a140a1a3814381a0816571a9418031) = box17503_11_gram1644_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a84398918384a140a1a3814381a0816571a9418031 box17503_11_gram1644_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a843989183 box17503_11_gram1644_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x906292313240213091a890a860a8a6978694325454a14251a9414031 box17503_11_gram1644_run16_eq (box17503_11_gram1644_run24_eq)))

def box17503_11_gram1644 : Tree 11 := .close 30 0x906292313240213091a890a860a8a6978694325454a14251a9414031645097a853a891a851a850a84398918384a140a1a3814381a0816571a9418031
private theorem box17503_11_gram1644_checked : box17503_11_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1642_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1644_run (by decide +kernel)

def box17503_11_gram1642 : Tree 11 := .split 42 0x93a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a86571a94161949183645093a854a193816571a371a941403175a871a851a84398a08751a461949184708387a184a1 1 8 (187267179800668) box17503_11_gram1643 box17503_11_gram1644
private theorem box17503_11_gram1642_checked : box17503_11_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1640_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1642_run box17503_11_gram1642_left_eq box17503_11_gram1642_right_eq box17503_11_gram1643_checked box17503_11_gram1644_checked

def box17503_11_gram1640 : Tree 11 := .split 13 0x9183938187a5918375a19381903151a850a89184918384a1a081 1 10 (112041907122222) box17503_11_gram1641 box17503_11_gram1642
private theorem box17503_11_gram1640_checked : box17503_11_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1630_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1640_run box17503_11_gram1640_left_eq box17503_11_gram1640_right_eq box17503_11_gram1641_checked box17503_11_gram1642_checked

def box17503_11_gram1630 : Tree 11 := .split 5 0xa083a381438184318031 8 10 (-12231384150710) box17503_11_gram1631 box17503_11_gram1640
private theorem box17503_11_gram1630_checked : box17503_11_gram1630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1622_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1630_run box17503_11_gram1630_left_eq box17503_11_gram1630_right_eq box17503_11_gram1631_checked box17503_11_gram1640_checked

def box17503_11_gram1622 : Tree 11 := .split 0 0x0 1 8 (175158244879040) box17503_11_gram1623 box17503_11_gram1630
theorem box17503_11_gram1622_checked : box17503_11_gram1622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1621_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1622_run box17503_11_gram1622_left_eq box17503_11_gram1622_right_eq box17503_11_gram1623_checked box17503_11_gram1630_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
