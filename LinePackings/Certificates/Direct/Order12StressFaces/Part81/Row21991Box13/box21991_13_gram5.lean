module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box13.Bounds

/-! # Gram checks for row 21991 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram4_left.bind (run row21991Orientation.signs 1 0x2153))).map Grid.toRows)
private def box21991_13_gram5_run0 : Option (Grid 12) := box21991_13_gram5_run0Rows.map Grid.ofRows
private theorem box21991_13_gram5_run0_eq : (box21991_13_gram4_left.bind (run row21991Orientation.signs 1 0x2153)) = box21991_13_gram5_run0 := by decide +kernel

private theorem box21991_13_gram5_run : box21991_13_gram4_left.bind (run row21991Orientation.signs 1 0x2153) = box21991_13_gram5_run0 :=
  box21991_13_gram5_run0_eq

private def box21991_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram5_run0 0 0 0 7 (172816878386013) false).map Grid.toRows)
private def box21991_13_gram5_left : Option (Grid 12) := box21991_13_gram5_leftRows.map Grid.ofRows
private theorem box21991_13_gram5_left_eq : splitChild? row21991Orientation.signs box21991_13_gram5_run0 0 0 0 7 (172816878386013) false = box21991_13_gram5_left := by decide +kernel

private def box21991_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram5_run0 0 0 0 7 (172816878386013) true).map Grid.toRows)
private def box21991_13_gram5_right : Option (Grid 12) := box21991_13_gram5_rightRows.map Grid.ofRows
private theorem box21991_13_gram5_right_eq : splitChild? row21991Orientation.signs box21991_13_gram5_run0 0 0 0 7 (172816878386013) true = box21991_13_gram5_right := by decide +kernel

private def box21991_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram5_left.bind (run row21991Orientation.signs 1 0x8270))).map Grid.toRows)
private def box21991_13_gram6_run0 : Option (Grid 12) := box21991_13_gram6_run0Rows.map Grid.ofRows
private theorem box21991_13_gram6_run0_eq : (box21991_13_gram5_left.bind (run row21991Orientation.signs 1 0x8270)) = box21991_13_gram6_run0 := by decide +kernel

private theorem box21991_13_gram6_run : box21991_13_gram5_left.bind (run row21991Orientation.signs 1 0x8270) = box21991_13_gram6_run0 :=
  box21991_13_gram6_run0_eq

private def box21991_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram6_run0 0 0 0 8 (116900681035792) false).map Grid.toRows)
private def box21991_13_gram6_left : Option (Grid 12) := box21991_13_gram6_leftRows.map Grid.ofRows
private theorem box21991_13_gram6_left_eq : splitChild? row21991Orientation.signs box21991_13_gram6_run0 0 0 0 8 (116900681035792) false = box21991_13_gram6_left := by decide +kernel

private def box21991_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram6_run0 0 0 0 8 (116900681035792) true).map Grid.toRows)
private def box21991_13_gram6_right : Option (Grid 12) := box21991_13_gram6_rightRows.map Grid.ofRows
private theorem box21991_13_gram6_right_eq : splitChild? row21991Orientation.signs box21991_13_gram6_run0 0 0 0 8 (116900681035792) true = box21991_13_gram6_right := by decide +kernel

private def box21991_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram6_left.bind (run row21991Orientation.signs 3 0x502121808210))).map Grid.toRows)
private def box21991_13_gram7_run0 : Option (Grid 12) := box21991_13_gram7_run0Rows.map Grid.ofRows
private theorem box21991_13_gram7_run0_eq : (box21991_13_gram6_left.bind (run row21991Orientation.signs 3 0x502121808210)) = box21991_13_gram7_run0 := by decide +kernel

private theorem box21991_13_gram7_run : box21991_13_gram6_left.bind (run row21991Orientation.signs 3 0x502121808210) = box21991_13_gram7_run0 :=
  box21991_13_gram7_run0_eq

def box21991_13_gram7 : Tree 12 := .close 3 0x502121808210
private theorem box21991_13_gram7_checked : box21991_13_gram7.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram7_run (by decide +kernel)

private def box21991_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram6_right.bind (run row21991Orientation.signs 32 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083215321809840827194a09460712032109083215398403210908321539840321073852153435194a0946053103210b087a087b083548150814081748021808130))).map Grid.toRows)
private def box21991_13_gram8_run0 : Option (Grid 12) := box21991_13_gram8_run0Rows.map Grid.ofRows
private theorem box21991_13_gram8_run0_eq : (box21991_13_gram6_right.bind (run row21991Orientation.signs 32 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083215321809840827194a09460712032109083215398403210908321539840321073852153435194a0946053103210b087a087b083548150814081748021808130)) = box21991_13_gram8_run0 := by decide +kernel

private def box21991_13_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram8_run0.bind (run row21991Orientation.signs 32 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083))).map Grid.toRows)
private def box21991_13_gram8_run32 : Option (Grid 12) := box21991_13_gram8_run32Rows.map Grid.ofRows
private theorem box21991_13_gram8_run32_eq : (box21991_13_gram8_run0.bind (run row21991Orientation.signs 32 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083)) = box21991_13_gram8_run32 := by decide +kernel

private def box21991_13_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram8_run32.bind (run row21991Orientation.signs 12 0x97b890832153764294a02180946098403210429692a39083))).map Grid.toRows)
private def box21991_13_gram8_run64 : Option (Grid 12) := box21991_13_gram8_run64Rows.map Grid.ofRows
private theorem box21991_13_gram8_run64_eq : (box21991_13_gram8_run32.bind (run row21991Orientation.signs 12 0x97b890832153764294a02180946098403210429692a39083)) = box21991_13_gram8_run64 := by decide +kernel

private theorem box21991_13_gram8_run : box21991_13_gram6_right.bind (run row21991Orientation.signs 76 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083215321809840827194a09460712032109083215398403210908321539840321073852153435194a0946053103210b087a087b083548150814081748021808130) = box21991_13_gram8_run64 :=
  run_from_eq row21991Orientation.signs 32 44 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083215321809840827194a09460712032109083215398403210908321539840321073852153435194a0946053103210b087a087b083548150814081748021808130 box21991_13_gram8_run0_eq (run_from_eq row21991Orientation.signs 32 12 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083 box21991_13_gram8_run32_eq (box21991_13_gram8_run64_eq))

private def box21991_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram8_run64 0 0 0 7 (154560606707767) false).map Grid.toRows)
private def box21991_13_gram8_left : Option (Grid 12) := box21991_13_gram8_leftRows.map Grid.ofRows
private theorem box21991_13_gram8_left_eq : splitChild? row21991Orientation.signs box21991_13_gram8_run64 0 0 0 7 (154560606707767) false = box21991_13_gram8_left := by decide +kernel

private def box21991_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram8_run64 0 0 0 7 (154560606707767) true).map Grid.toRows)
private def box21991_13_gram8_right : Option (Grid 12) := box21991_13_gram8_rightRows.map Grid.ofRows
private theorem box21991_13_gram8_right_eq : splitChild? row21991Orientation.signs box21991_13_gram8_run64 0 0 0 7 (154560606707767) true = box21991_13_gram8_right := by decide +kernel

private def box21991_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram8_left.bind (run row21991Orientation.signs 32 0xa094a064906490a3a38260728271403176b0b6a094a043a032a0b690a690a9609460a640713082103210a287b087a087b0759083215360728271735176902180827098407520712082103210))).map Grid.toRows)
private def box21991_13_gram9_run0 : Option (Grid 12) := box21991_13_gram9_run0Rows.map Grid.ofRows
private theorem box21991_13_gram9_run0_eq : (box21991_13_gram8_left.bind (run row21991Orientation.signs 32 0xa094a064906490a3a38260728271403176b0b6a094a043a032a0b690a690a9609460a640713082103210a287b087a087b0759083215360728271735176902180827098407520712082103210)) = box21991_13_gram9_run0 := by decide +kernel

private def box21991_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram9_run0.bind (run row21991Orientation.signs 6 0xa094a064906490a3a3826072))).map Grid.toRows)
private def box21991_13_gram9_run32 : Option (Grid 12) := box21991_13_gram9_run32Rows.map Grid.ofRows
private theorem box21991_13_gram9_run32_eq : (box21991_13_gram9_run0.bind (run row21991Orientation.signs 6 0xa094a064906490a3a3826072)) = box21991_13_gram9_run32 := by decide +kernel

private theorem box21991_13_gram9_run : box21991_13_gram8_left.bind (run row21991Orientation.signs 38 0xa094a064906490a3a38260728271403176b0b6a094a043a032a0b690a690a9609460a640713082103210a287b087a087b0759083215360728271735176902180827098407520712082103210) = box21991_13_gram9_run32 :=
  run_from_eq row21991Orientation.signs 32 6 0xa094a064906490a3a38260728271403176b0b6a094a043a032a0b690a690a9609460a640713082103210a287b087a087b0759083215360728271735176902180827098407520712082103210 box21991_13_gram9_run0_eq (box21991_13_gram9_run32_eq)

def box21991_13_gram9 : Tree 12 := .close 38 0xa094a064906490a3a38260728271403176b0b6a094a043a032a0b690a690a9609460a640713082103210a287b087a087b0759083215360728271735176902180827098407520712082103210
private theorem box21991_13_gram9_checked : box21991_13_gram9.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram9_run (by decide +kernel)

private def box21991_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram8_right.bind (run row21991Orientation.signs 10 0x8430841043104096607294a0769097b0b087a087))).map Grid.toRows)
private def box21991_13_gram10_run0 : Option (Grid 12) := box21991_13_gram10_run0Rows.map Grid.ofRows
private theorem box21991_13_gram10_run0_eq : (box21991_13_gram8_right.bind (run row21991Orientation.signs 10 0x8430841043104096607294a0769097b0b087a087)) = box21991_13_gram10_run0 := by decide +kernel

private theorem box21991_13_gram10_run : box21991_13_gram8_right.bind (run row21991Orientation.signs 10 0x8430841043104096607294a0769097b0b087a087) = box21991_13_gram10_run0 :=
  box21991_13_gram10_run0_eq

def box21991_13_gram10 : Tree 12 := .close 10 0x8430841043104096607294a0769097b0b087a087
private theorem box21991_13_gram10_checked : box21991_13_gram10.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram10_run (by decide +kernel)

def box21991_13_gram8 : Tree 12 := .split 76 0x97b890832153764294a02180946098403210429692a39083a253827194a0218094609840712090832153827194a0218094609840712032109083827194a0218094609840712090832153827194a094609840712032109083215321809840827194a09460712032109083215398403210908321539840321073852153435194a0946053103210b087a087b083548150814081748021808130 0 7 (154560606707767) box21991_13_gram9 box21991_13_gram10
private theorem box21991_13_gram8_checked : box21991_13_gram8.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram8_run box21991_13_gram8_left_eq box21991_13_gram8_right_eq box21991_13_gram9_checked box21991_13_gram10_checked

def box21991_13_gram6 : Tree 12 := .split 1 0x8270 0 8 (116900681035792) box21991_13_gram7 box21991_13_gram8
private theorem box21991_13_gram6_checked : box21991_13_gram6.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram6_run box21991_13_gram6_left_eq box21991_13_gram6_right_eq box21991_13_gram7_checked box21991_13_gram8_checked

private def box21991_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram5_right.bind (run row21991Orientation.signs 4 0x946090a3a0878270))).map Grid.toRows)
private def box21991_13_gram11_run0 : Option (Grid 12) := box21991_13_gram11_run0Rows.map Grid.ofRows
private theorem box21991_13_gram11_run0_eq : (box21991_13_gram5_right.bind (run row21991Orientation.signs 4 0x946090a3a0878270)) = box21991_13_gram11_run0 := by decide +kernel

private theorem box21991_13_gram11_run : box21991_13_gram5_right.bind (run row21991Orientation.signs 4 0x946090a3a0878270) = box21991_13_gram11_run0 :=
  box21991_13_gram11_run0_eq

private def box21991_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram11_run0 0 0 0 8 (116900681035792) false).map Grid.toRows)
private def box21991_13_gram11_left : Option (Grid 12) := box21991_13_gram11_leftRows.map Grid.ofRows
private theorem box21991_13_gram11_left_eq : splitChild? row21991Orientation.signs box21991_13_gram11_run0 0 0 0 8 (116900681035792) false = box21991_13_gram11_left := by decide +kernel

private def box21991_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram11_run0 0 0 0 8 (116900681035792) true).map Grid.toRows)
private def box21991_13_gram11_right : Option (Grid 12) := box21991_13_gram11_rightRows.map Grid.ofRows
private theorem box21991_13_gram11_right_eq : splitChild? row21991Orientation.signs box21991_13_gram11_run0 0 0 0 8 (116900681035792) true = box21991_13_gram11_right := by decide +kernel

private def box21991_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram11_left.bind (run row21991Orientation.signs 2 0x50212180))).map Grid.toRows)
private def box21991_13_gram12_run0 : Option (Grid 12) := box21991_13_gram12_run0Rows.map Grid.ofRows
private theorem box21991_13_gram12_run0_eq : (box21991_13_gram11_left.bind (run row21991Orientation.signs 2 0x50212180)) = box21991_13_gram12_run0 := by decide +kernel

private theorem box21991_13_gram12_run : box21991_13_gram11_left.bind (run row21991Orientation.signs 2 0x50212180) = box21991_13_gram12_run0 :=
  box21991_13_gram12_run0_eq

def box21991_13_gram12 : Tree 12 := .close 2 0x50212180
private theorem box21991_13_gram12_checked : box21991_13_gram12.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram12_run (by decide +kernel)

private def box21991_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram11_right.bind (run row21991Orientation.signs 15 0x3210a2532153321021535310321097b8b083548150814081218098408130))).map Grid.toRows)
private def box21991_13_gram13_run0 : Option (Grid 12) := box21991_13_gram13_run0Rows.map Grid.ofRows
private theorem box21991_13_gram13_run0_eq : (box21991_13_gram11_right.bind (run row21991Orientation.signs 15 0x3210a2532153321021535310321097b8b083548150814081218098408130)) = box21991_13_gram13_run0 := by decide +kernel

private theorem box21991_13_gram13_run : box21991_13_gram11_right.bind (run row21991Orientation.signs 15 0x3210a2532153321021535310321097b8b083548150814081218098408130) = box21991_13_gram13_run0 :=
  box21991_13_gram13_run0_eq

private def box21991_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram13_run0 0 0 0 7 (191073150064259) false).map Grid.toRows)
private def box21991_13_gram13_left : Option (Grid 12) := box21991_13_gram13_leftRows.map Grid.ofRows
private theorem box21991_13_gram13_left_eq : splitChild? row21991Orientation.signs box21991_13_gram13_run0 0 0 0 7 (191073150064259) false = box21991_13_gram13_left := by decide +kernel

private def box21991_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram13_run0 0 0 0 7 (191073150064259) true).map Grid.toRows)
private def box21991_13_gram13_right : Option (Grid 12) := box21991_13_gram13_rightRows.map Grid.ofRows
private theorem box21991_13_gram13_right_eq : splitChild? row21991Orientation.signs box21991_13_gram13_run0 0 0 0 7 (191073150064259) true = box21991_13_gram13_right := by decide +kernel

private def box21991_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram13_left.bind (run row21991Orientation.signs 32 0x4362634142316130631043104296409661a492a39083a263435194a043a0a6906130541098ba63a94096908394a063a0a960a64098ba4096908360727690a960a64098b7607297b094a07690908398b7b09797b09840a130b087a087))).map Grid.toRows)
private def box21991_13_gram14_run0 : Option (Grid 12) := box21991_13_gram14_run0Rows.map Grid.ofRows
private theorem box21991_13_gram14_run0_eq : (box21991_13_gram13_left.bind (run row21991Orientation.signs 32 0x4362634142316130631043104296409661a492a39083a263435194a043a0a6906130541098ba63a94096908394a063a0a960a64098ba4096908360727690a960a64098b7607297b094a07690908398b7b09797b09840a130b087a087)) = box21991_13_gram14_run0 := by decide +kernel

private def box21991_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram14_run0.bind (run row21991Orientation.signs 14 0x4362634142316130631043104296409661a492a39083a263435194a0))).map Grid.toRows)
private def box21991_13_gram14_run32 : Option (Grid 12) := box21991_13_gram14_run32Rows.map Grid.ofRows
private theorem box21991_13_gram14_run32_eq : (box21991_13_gram14_run0.bind (run row21991Orientation.signs 14 0x4362634142316130631043104296409661a492a39083a263435194a0)) = box21991_13_gram14_run32 := by decide +kernel

private theorem box21991_13_gram14_run : box21991_13_gram13_left.bind (run row21991Orientation.signs 46 0x4362634142316130631043104296409661a492a39083a263435194a043a0a6906130541098ba63a94096908394a063a0a960a64098ba4096908360727690a960a64098b7607297b094a07690908398b7b09797b09840a130b087a087) = box21991_13_gram14_run32 :=
  run_from_eq row21991Orientation.signs 32 14 0x4362634142316130631043104296409661a492a39083a263435194a043a0a6906130541098ba63a94096908394a063a0a960a64098ba4096908360727690a960a64098b7607297b094a07690908398b7b09797b09840a130b087a087 box21991_13_gram14_run0_eq (box21991_13_gram14_run32_eq)

def box21991_13_gram14 : Tree 12 := .close 46 0x4362634142316130631043104296409661a492a39083a263435194a043a0a6906130541098ba63a94096908394a063a0a960a64098ba4096908360727690a960a64098b7607297b094a07690908398b7b09797b09840a130b087a087
private theorem box21991_13_gram14_checked : box21991_13_gram14.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram14_run (by decide +kernel)

private def box21991_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram13_right.bind (run row21991Orientation.signs 14 0x94a098b7a097b17590a397b07130a3b873b8b387b087a087b3757380))).map Grid.toRows)
private def box21991_13_gram15_run0 : Option (Grid 12) := box21991_13_gram15_run0Rows.map Grid.ofRows
private theorem box21991_13_gram15_run0_eq : (box21991_13_gram13_right.bind (run row21991Orientation.signs 14 0x94a098b7a097b17590a397b07130a3b873b8b387b087a087b3757380)) = box21991_13_gram15_run0 := by decide +kernel

private theorem box21991_13_gram15_run : box21991_13_gram13_right.bind (run row21991Orientation.signs 14 0x94a098b7a097b17590a397b07130a3b873b8b387b087a087b3757380) = box21991_13_gram15_run0 :=
  box21991_13_gram15_run0_eq

private def box21991_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram15_run0 0 0 0 8 (132305471153577) false).map Grid.toRows)
private def box21991_13_gram15_left : Option (Grid 12) := box21991_13_gram15_leftRows.map Grid.ofRows
private theorem box21991_13_gram15_left_eq : splitChild? row21991Orientation.signs box21991_13_gram15_run0 0 0 0 8 (132305471153577) false = box21991_13_gram15_left := by decide +kernel

private def box21991_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_13_gram15_run0 0 0 0 8 (132305471153577) true).map Grid.toRows)
private def box21991_13_gram15_right : Option (Grid 12) := box21991_13_gram15_rightRows.map Grid.ofRows
private theorem box21991_13_gram15_right_eq : splitChild? row21991Orientation.signs box21991_13_gram15_run0 0 0 0 8 (132305471153577) true = box21991_13_gram15_right := by decide +kernel

private def box21991_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram15_left.bind (run row21991Orientation.signs 7 0x4296928342813251218081308210))).map Grid.toRows)
private def box21991_13_gram16_run0 : Option (Grid 12) := box21991_13_gram16_run0Rows.map Grid.ofRows
private theorem box21991_13_gram16_run0_eq : (box21991_13_gram15_left.bind (run row21991Orientation.signs 7 0x4296928342813251218081308210)) = box21991_13_gram16_run0 := by decide +kernel

private theorem box21991_13_gram16_run : box21991_13_gram15_left.bind (run row21991Orientation.signs 7 0x4296928342813251218081308210) = box21991_13_gram16_run0 :=
  box21991_13_gram16_run0_eq

def box21991_13_gram16 : Tree 12 := .close 7 0x4296928342813251218081308210
private theorem box21991_13_gram16_checked : box21991_13_gram16.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box21991_13_gram16_run (by decide +kernel)

private def box21991_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram15_right.bind (run row21991Orientation.signs 32 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296b375b17561a492a3a253215397b086a094a0a690a1307130851053103210a3b873b871b8b387b087a087b3759083438142815081408186907380218082708130))).map Grid.toRows)
private def box21991_13_gram17_run0 : Option (Grid 12) := box21991_13_gram17_run0Rows.map Grid.ofRows
private theorem box21991_13_gram17_run0_eq : (box21991_13_gram15_right.bind (run row21991Orientation.signs 32 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296b375b17561a492a3a253215397b086a094a0a690a1307130851053103210a3b873b871b8b387b087a087b3759083438142815081408186907380218082708130)) = box21991_13_gram17_run0 := by decide +kernel

private def box21991_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram17_run0.bind (run row21991Orientation.signs 32 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296))).map Grid.toRows)
private def box21991_13_gram17_run32 : Option (Grid 12) := box21991_13_gram17_run32Rows.map Grid.ofRows
private theorem box21991_13_gram17_run32_eq : (box21991_13_gram17_run0.bind (run row21991Orientation.signs 32 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296)) = box21991_13_gram17_run32 := by decide +kernel

private def box21991_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_13_gram17_run32.bind (run row21991Orientation.signs 22 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a240))).map Grid.toRows)
private def box21991_13_gram17_run64 : Option (Grid 12) := box21991_13_gram17_run64Rows.map Grid.ofRows
private theorem box21991_13_gram17_run64_eq : (box21991_13_gram17_run32.bind (run row21991Orientation.signs 22 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a240)) = box21991_13_gram17_run64 := by decide +kernel

private theorem box21991_13_gram17_run : box21991_13_gram15_right.bind (run row21991Orientation.signs 86 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296b375b17561a492a3a253215397b086a094a0a690a1307130851053103210a3b873b871b8b387b087a087b3759083438142815081408186907380218082708130) = box21991_13_gram17_run64 :=
  run_from_eq row21991Orientation.signs 32 54 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296b375b17561a492a3a253215397b086a094a0a690a1307130851053103210a3b873b871b8b387b087a087b3759083438142815081408186907380218082708130 box21991_13_gram17_run0_eq (run_from_eq row21991Orientation.signs 32 22 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296 box21991_13_gram17_run32_eq (box21991_13_gram17_run64_eq))

def box21991_13_gram17 : Tree 12 := .close 86 0x2196917561a49264978392839853914343a26182753286b14281827186218421432194a0b690a6909460a24071303210a3b873b8a1b871b895b785b7b387b18742967385b375b17561a421a492a39083a253b05186103210a5b875b8a3b873b871b898b7b387b187a1874296b375b17561a492a3a253215397b086a094a0a690a1307130851053103210a3b873b871b8b387b087a087b3759083438142815081408186907380218082708130
private theorem box21991_13_gram17_checked : box21991_13_gram17.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box21991_13_gram17_run (by decide +kernel)

def box21991_13_gram15 : Tree 12 := .split 14 0x94a098b7a097b17590a397b07130a3b873b8b387b087a087b3757380 0 8 (132305471153577) box21991_13_gram16 box21991_13_gram17
private theorem box21991_13_gram15_checked : box21991_13_gram15.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram15_run box21991_13_gram15_left_eq box21991_13_gram15_right_eq box21991_13_gram16_checked box21991_13_gram17_checked

def box21991_13_gram13 : Tree 12 := .split 15 0x3210a2532153321021535310321097b8b083548150814081218098408130 0 7 (191073150064259) box21991_13_gram14 box21991_13_gram15
private theorem box21991_13_gram13_checked : box21991_13_gram13.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram13_run box21991_13_gram13_left_eq box21991_13_gram13_right_eq box21991_13_gram14_checked box21991_13_gram15_checked

def box21991_13_gram11 : Tree 12 := .split 4 0x946090a3a0878270 0 8 (116900681035792) box21991_13_gram12 box21991_13_gram13
private theorem box21991_13_gram11_checked : box21991_13_gram11.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box21991_13_gram11_run box21991_13_gram11_left_eq box21991_13_gram11_right_eq box21991_13_gram12_checked box21991_13_gram13_checked

def box21991_13_gram5 : Tree 12 := .split 1 0x2153 0 7 (172816878386013) box21991_13_gram6 box21991_13_gram11
theorem box21991_13_gram5_checked : box21991_13_gram5.checkToFrom row21991Orientation.signs (fun _ => false) box21991_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box21991_13_gram5_run box21991_13_gram5_left_eq box21991_13_gram5_right_eq box21991_13_gram6_checked box21991_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
