module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram336_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285))).map Grid.toRows)
private def box17503_0_gram337_run0 : Option (Grid 11) := box17503_0_gram337_run0Rows.map Grid.ofRows
private theorem box17503_0_gram337_run0_eq : (box17503_0_gram336_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285)) = box17503_0_gram337_run0 := by decide +kernel

private theorem box17503_0_gram337_run : box17503_0_gram336_left.bind (run row17503Orientation.signs 6 0x82a5a28582a5a28582a5a285) = box17503_0_gram337_run0 :=
  box17503_0_gram337_run0_eq

private def box17503_0_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram337_run0 0 0 1 8 (144368974824377) false).map Grid.toRows)
private def box17503_0_gram337_left : Option (Grid 11) := box17503_0_gram337_leftRows.map Grid.ofRows
private theorem box17503_0_gram337_left_eq : splitChild? row17503Orientation.signs box17503_0_gram337_run0 0 0 1 8 (144368974824377) false = box17503_0_gram337_left := by decide +kernel

private def box17503_0_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram337_run0 0 0 1 8 (144368974824377) true).map Grid.toRows)
private def box17503_0_gram337_right : Option (Grid 11) := box17503_0_gram337_rightRows.map Grid.ofRows
private theorem box17503_0_gram337_right_eq : splitChild? row17503Orientation.signs box17503_0_gram337_run0 0 0 1 8 (144368974824377) true = box17503_0_gram337_right := by decide +kernel

private def box17503_0_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram337_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_0_gram338_run0 : Option (Grid 11) := box17503_0_gram338_run0Rows.map Grid.ofRows
private theorem box17503_0_gram338_run0_eq : (box17503_0_gram337_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_0_gram338_run0 := by decide +kernel

private theorem box17503_0_gram338_run : box17503_0_gram337_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_0_gram338_run0 :=
  box17503_0_gram338_run0_eq

private def box17503_0_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram338_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram338_left : Option (Grid 11) := box17503_0_gram338_leftRows.map Grid.ofRows
private theorem box17503_0_gram338_left_eq : splitChild? row17503Orientation.signs box17503_0_gram338_run0 0 0 1 10 (116609310415177) false = box17503_0_gram338_left := by decide +kernel

private def box17503_0_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram338_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram338_right : Option (Grid 11) := box17503_0_gram338_rightRows.map Grid.ofRows
private theorem box17503_0_gram338_right_eq : splitChild? row17503Orientation.signs box17503_0_gram338_run0 0 0 1 10 (116609310415177) true = box17503_0_gram338_right := by decide +kernel

private def box17503_0_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram338_left.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_0_gram339_run0 : Option (Grid 11) := box17503_0_gram339_run0Rows.map Grid.ofRows
private theorem box17503_0_gram339_run0_eq : (box17503_0_gram338_left.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_0_gram339_run0 := by decide +kernel

private theorem box17503_0_gram339_run : box17503_0_gram338_left.bind (run row17503Orientation.signs 1 0x84a1) = box17503_0_gram339_run0 :=
  box17503_0_gram339_run0_eq

private def box17503_0_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram339_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram339_left : Option (Grid 11) := box17503_0_gram339_leftRows.map Grid.ofRows
private theorem box17503_0_gram339_left_eq : splitChild? row17503Orientation.signs box17503_0_gram339_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram339_left := by decide +kernel

private def box17503_0_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram339_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram339_right : Option (Grid 11) := box17503_0_gram339_rightRows.map Grid.ofRows
private theorem box17503_0_gram339_right_eq : splitChild? row17503Orientation.signs box17503_0_gram339_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram339_right := by decide +kernel

private def box17503_0_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram339_left.bind (run row17503Orientation.signs 2 0x91a884a1))).map Grid.toRows)
private def box17503_0_gram340_run0 : Option (Grid 11) := box17503_0_gram340_run0Rows.map Grid.ofRows
private theorem box17503_0_gram340_run0_eq : (box17503_0_gram339_left.bind (run row17503Orientation.signs 2 0x91a884a1)) = box17503_0_gram340_run0 := by decide +kernel

private theorem box17503_0_gram340_run : box17503_0_gram339_left.bind (run row17503Orientation.signs 2 0x91a884a1) = box17503_0_gram340_run0 :=
  box17503_0_gram340_run0_eq

private def box17503_0_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram340_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram340_left : Option (Grid 11) := box17503_0_gram340_leftRows.map Grid.ofRows
private theorem box17503_0_gram340_left_eq : splitChild? row17503Orientation.signs box17503_0_gram340_run0 0 0 1 8 (119229662738392) false = box17503_0_gram340_left := by decide +kernel

private def box17503_0_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram340_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram340_right : Option (Grid 11) := box17503_0_gram340_rightRows.map Grid.ofRows
private theorem box17503_0_gram340_right_eq : splitChild? row17503Orientation.signs box17503_0_gram340_run0 0 0 1 8 (119229662738392) true = box17503_0_gram340_right := by decide +kernel

private def box17503_0_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram340_left.bind (run row17503Orientation.signs 8 0x8231321021a7729682a5a2859281a271823121803210729697a192a1a98180312180))).map Grid.toRows)
private def box17503_0_gram341_run0 : Option (Grid 11) := box17503_0_gram341_run0Rows.map Grid.ofRows
private theorem box17503_0_gram341_run0_eq : (box17503_0_gram340_left.bind (run row17503Orientation.signs 8 0x8231321021a7729682a5a2859281a271823121803210729697a192a1a98180312180)) = box17503_0_gram341_run0 := by decide +kernel

private def box17503_0_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram341_run0.bind (run row17503Orientation.signs 8 0x8231321021a7729682a5a2859281a2718231))).map Grid.toRows)
private def box17503_0_gram341_run8 : Option (Grid 11) := box17503_0_gram341_run8Rows.map Grid.ofRows
private theorem box17503_0_gram341_run8_eq : (box17503_0_gram341_run0.bind (run row17503Orientation.signs 8 0x8231321021a7729682a5a2859281a2718231)) = box17503_0_gram341_run8 := by decide +kernel

private def box17503_0_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram341_run8.bind (run row17503Orientation.signs 1 0x8231))).map Grid.toRows)
private def box17503_0_gram341_run16 : Option (Grid 11) := box17503_0_gram341_run16Rows.map Grid.ofRows
private theorem box17503_0_gram341_run16_eq : (box17503_0_gram341_run8.bind (run row17503Orientation.signs 1 0x8231)) = box17503_0_gram341_run16 := by decide +kernel

private theorem box17503_0_gram341_run : box17503_0_gram340_left.bind (run row17503Orientation.signs 17 0x8231321021a7729682a5a2859281a271823121803210729697a192a1a98180312180) = box17503_0_gram341_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8231321021a7729682a5a2859281a271823121803210729697a192a1a98180312180 box17503_0_gram341_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8231321021a7729682a5a2859281a2718231 box17503_0_gram341_run8_eq (box17503_0_gram341_run16_eq))

def box17503_0_gram341 : Tree 11 := .close 17 0x8231321021a7729682a5a2859281a271823121803210729697a192a1a98180312180
private theorem box17503_0_gram341_checked : box17503_0_gram341.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram340_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram341_run (by decide +kernel)

private def box17503_0_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram340_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a94191a871a47483718387a184a143818031))).map Grid.toRows)
private def box17503_0_gram342_run0 : Option (Grid 11) := box17503_0_gram342_run0Rows.map Grid.ofRows
private theorem box17503_0_gram342_run0_eq : (box17503_0_gram340_right.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a94191a871a47483718387a184a143818031)) = box17503_0_gram342_run0 := by decide +kernel

private def box17503_0_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram342_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a941))).map Grid.toRows)
private def box17503_0_gram342_run8 : Option (Grid 11) := box17503_0_gram342_run8Rows.map Grid.ofRows
private theorem box17503_0_gram342_run8_eq : (box17503_0_gram342_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a941)) = box17503_0_gram342_run8 := by decide +kernel

private def box17503_0_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram342_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2717296718397a1))).map Grid.toRows)
private def box17503_0_gram342_run16 : Option (Grid 11) := box17503_0_gram342_run16Rows.map Grid.ofRows
private theorem box17503_0_gram342_run16_eq : (box17503_0_gram342_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a18231218082a5a2717296718397a1)) = box17503_0_gram342_run16 := by decide +kernel

private def box17503_0_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram342_run16.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_0_gram342_run24 : Option (Grid 11) := box17503_0_gram342_run24Rows.map Grid.ofRows
private theorem box17503_0_gram342_run24_eq : (box17503_0_gram342_run16.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_0_gram342_run24 := by decide +kernel

private theorem box17503_0_gram342_run : box17503_0_gram340_right.bind (run row17503Orientation.signs 27 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a94191a871a47483718387a184a143818031) = box17503_0_gram342_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a94191a871a47483718387a184a143818031 box17503_0_gram342_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a941 box17503_0_gram342_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a28592a18231218082a5a2717296718397a1 box17503_0_gram342_run16_eq (box17503_0_gram342_run24_eq)))

def box17503_0_gram342 : Tree 11 := .close 27 0x21a77296a28592a18231218082a5a2717296718397a187a171a4718387a174a192a172a1a94191a871a47483718387a184a143818031
private theorem box17503_0_gram342_checked : box17503_0_gram342.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram340_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram342_run (by decide +kernel)

def box17503_0_gram340 : Tree 11 := .split 2 0x91a884a1 1 8 (119229662738392) box17503_0_gram341 box17503_0_gram342
private theorem box17503_0_gram340_checked : box17503_0_gram340.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram339_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram340_run box17503_0_gram340_left_eq box17503_0_gram340_right_eq box17503_0_gram341_checked box17503_0_gram342_checked

private theorem box17503_0_gram343_run : box17503_0_gram339_right.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram339_right :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram339_right

private def box17503_0_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram339_right 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram343_left : Option (Grid 11) := box17503_0_gram343_leftRows.map Grid.ofRows
private theorem box17503_0_gram343_left_eq : splitChild? row17503Orientation.signs box17503_0_gram339_right 0 0 1 8 (119229662738392) false = box17503_0_gram343_left := by decide +kernel

private def box17503_0_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram339_right 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram343_right : Option (Grid 11) := box17503_0_gram343_rightRows.map Grid.ofRows
private theorem box17503_0_gram343_right_eq : splitChild? row17503Orientation.signs box17503_0_gram339_right 0 0 1 8 (119229662738392) true = box17503_0_gram343_right := by decide +kernel

private def box17503_0_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram343_left.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285823121803210a9814381408180312180))).map Grid.toRows)
private def box17503_0_gram344_run0 : Option (Grid 11) := box17503_0_gram344_run0Rows.map Grid.ofRows
private theorem box17503_0_gram344_run0_eq : (box17503_0_gram343_left.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285823121803210a9814381408180312180)) = box17503_0_gram344_run0 := by decide +kernel

private def box17503_0_gram344_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram344_run0.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285))).map Grid.toRows)
private def box17503_0_gram344_run8 : Option (Grid 11) := box17503_0_gram344_run8Rows.map Grid.ofRows
private theorem box17503_0_gram344_run8_eq : (box17503_0_gram344_run0.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285)) = box17503_0_gram344_run8 := by decide +kernel

private def box17503_0_gram344_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram344_run8.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a1))).map Grid.toRows)
private def box17503_0_gram344_run16 : Option (Grid 11) := box17503_0_gram344_run16Rows.map Grid.ofRows
private theorem box17503_0_gram344_run16_eq : (box17503_0_gram344_run8.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a1)) = box17503_0_gram344_run16 := by decide +kernel

private def box17503_0_gram344_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram344_run16.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a1928132818231213061203210))).map Grid.toRows)
private def box17503_0_gram344_run24 : Option (Grid 11) := box17503_0_gram344_run24Rows.map Grid.ofRows
private theorem box17503_0_gram344_run24_eq : (box17503_0_gram344_run16.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372917242a1928132818231213061203210)) = box17503_0_gram344_run24 := by decide +kernel

private def box17503_0_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram344_run24.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372))).map Grid.toRows)
private def box17503_0_gram344_run32 : Option (Grid 11) := box17503_0_gram344_run32Rows.map Grid.ofRows
private theorem box17503_0_gram344_run32_eq : (box17503_0_gram344_run24.bind (run row17503Orientation.signs 8 0x21766194645354a26592958291826372)) = box17503_0_gram344_run32 := by decide +kernel

private theorem box17503_0_gram344_run : box17503_0_gram343_left.bind (run row17503Orientation.signs 40 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285823121803210a9814381408180312180) = box17503_0_gram344_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285823121803210a9814381408180312180 box17503_0_gram344_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285 box17503_0_gram344_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a1 box17503_0_gram344_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x21766194645354a26592958291826372917242a1928132818231213061203210 box17503_0_gram344_run24_eq (box17503_0_gram344_run32_eq))))

def box17503_0_gram344 : Tree 11 := .close 40 0x21766194645354a26592958291826372917242a192813281823121306120321053a872964296927682a5a28592a172a132818231a32121804210321082a5a285823121803210a9814381408180312180
private theorem box17503_0_gram344_checked : box17503_0_gram344.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram343_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram344_run (by decide +kernel)

private def box17503_0_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram343_right.bind (run row17503Orientation.signs 4 0x75a851a887a18031))).map Grid.toRows)
private def box17503_0_gram345_run0 : Option (Grid 11) := box17503_0_gram345_run0Rows.map Grid.ofRows
private theorem box17503_0_gram345_run0_eq : (box17503_0_gram343_right.bind (run row17503Orientation.signs 4 0x75a851a887a18031)) = box17503_0_gram345_run0 := by decide +kernel

private theorem box17503_0_gram345_run : box17503_0_gram343_right.bind (run row17503Orientation.signs 4 0x75a851a887a18031) = box17503_0_gram345_run0 :=
  box17503_0_gram345_run0_eq

private def box17503_0_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram345_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram345_left : Option (Grid 11) := box17503_0_gram345_leftRows.map Grid.ofRows
private theorem box17503_0_gram345_left_eq : splitChild? row17503Orientation.signs box17503_0_gram345_run0 0 0 1 10 (103602928984982) false = box17503_0_gram345_left := by decide +kernel

private def box17503_0_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram345_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram345_right : Option (Grid 11) := box17503_0_gram345_rightRows.map Grid.ofRows
private theorem box17503_0_gram345_right_eq : splitChild? row17503Orientation.signs box17503_0_gram345_run0 0 0 1 10 (103602928984982) true = box17503_0_gram345_right := by decide +kernel

private def box17503_0_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram345_left.bind (run row17503Orientation.signs 8 0xa38553a84031908393814381918475a184a1a371))).map Grid.toRows)
private def box17503_0_gram346_run0 : Option (Grid 11) := box17503_0_gram346_run0Rows.map Grid.ofRows
private theorem box17503_0_gram346_run0_eq : (box17503_0_gram345_left.bind (run row17503Orientation.signs 8 0xa38553a84031908393814381918475a184a1a371)) = box17503_0_gram346_run0 := by decide +kernel

private def box17503_0_gram346_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram346_run0.bind (run row17503Orientation.signs 2 0xa38553a8))).map Grid.toRows)
private def box17503_0_gram346_run8 : Option (Grid 11) := box17503_0_gram346_run8Rows.map Grid.ofRows
private theorem box17503_0_gram346_run8_eq : (box17503_0_gram346_run0.bind (run row17503Orientation.signs 2 0xa38553a8)) = box17503_0_gram346_run8 := by decide +kernel

private theorem box17503_0_gram346_run : box17503_0_gram345_left.bind (run row17503Orientation.signs 10 0xa38553a84031908393814381918475a184a1a371) = box17503_0_gram346_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa38553a84031908393814381918475a184a1a371 box17503_0_gram346_run0_eq (box17503_0_gram346_run8_eq)

private def box17503_0_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram346_run8 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram346_left : Option (Grid 11) := box17503_0_gram346_leftRows.map Grid.ofRows
private theorem box17503_0_gram346_left_eq : splitChild? row17503Orientation.signs box17503_0_gram346_run8 0 0 8 10 (-155628454705763) false = box17503_0_gram346_left := by decide +kernel

private def box17503_0_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram346_run8 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram346_right : Option (Grid 11) := box17503_0_gram346_rightRows.map Grid.ofRows
private theorem box17503_0_gram346_right_eq : splitChild? row17503Orientation.signs box17503_0_gram346_run8 0 0 8 10 (-155628454705763) true = box17503_0_gram346_right := by decide +kernel

private def box17503_0_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram346_left.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381a94153a891a851a8748387a184a1a081))).map Grid.toRows)
private def box17503_0_gram347_run0 : Option (Grid 11) := box17503_0_gram347_run0Rows.map Grid.ofRows
private theorem box17503_0_gram347_run0_eq : (box17503_0_gram346_left.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381a94153a891a851a8748387a184a1a081)) = box17503_0_gram347_run0 := by decide +kernel

private def box17503_0_gram347_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram347_run0.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381))).map Grid.toRows)
private def box17503_0_gram347_run8 : Option (Grid 11) := box17503_0_gram347_run8Rows.map Grid.ofRows
private theorem box17503_0_gram347_run8_eq : (box17503_0_gram347_run0.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381)) = box17503_0_gram347_run8 := by decide +kernel

private def box17503_0_gram347_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram347_run8.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371))).map Grid.toRows)
private def box17503_0_gram347_run16 : Option (Grid 11) := box17503_0_gram347_run16Rows.map Grid.ofRows
private theorem box17503_0_gram347_run16_eq : (box17503_0_gram347_run8.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371)) = box17503_0_gram347_run16 := by decide +kernel

private def box17503_0_gram347_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram347_run16.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1))).map Grid.toRows)
private def box17503_0_gram347_run24 : Option (Grid 11) := box17503_0_gram347_run24Rows.map Grid.ofRows
private theorem box17503_0_gram347_run24_eq : (box17503_0_gram347_run16.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1)) = box17503_0_gram347_run24 := by decide +kernel

private def box17503_0_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram347_run24.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a1))).map Grid.toRows)
private def box17503_0_gram347_run32 : Option (Grid 11) := box17503_0_gram347_run32Rows.map Grid.ofRows
private theorem box17503_0_gram347_run32_eq : (box17503_0_gram347_run24.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a1)) = box17503_0_gram347_run32 := by decide +kernel

private def box17503_0_gram347_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram347_run32.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9))).map Grid.toRows)
private def box17503_0_gram347_run40 : Option (Grid 11) := box17503_0_gram347_run40Rows.map Grid.ofRows
private theorem box17503_0_gram347_run40_eq : (box17503_0_gram347_run32.bind (run row17503Orientation.signs 8 0x605260816571869086306120631061a990626052a6716571612061a9)) = box17503_0_gram347_run40 := by decide +kernel

private def box17503_0_gram347_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram347_run40.bind (run row17503Orientation.signs 6 0x605260816571869086306120))).map Grid.toRows)
private def box17503_0_gram347_run48 : Option (Grid 11) := box17503_0_gram347_run48Rows.map Grid.ofRows
private theorem box17503_0_gram347_run48_eq : (box17503_0_gram347_run40.bind (run row17503Orientation.signs 6 0x605260816571869086306120)) = box17503_0_gram347_run48 := by decide +kernel

private theorem box17503_0_gram347_run : box17503_0_gram346_left.bind (run row17503Orientation.signs 54 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381a94153a891a851a8748387a184a1a081) = box17503_0_gram347_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381a94153a891a851a8748387a184a1a081 box17503_0_gram347_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381 box17503_0_gram347_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371 box17503_0_gram347_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1 box17503_0_gram347_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a1 box17503_0_gram347_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x605260816571869086306120631061a990626052a6716571612061a9 box17503_0_gram347_run40_eq (box17503_0_gram347_run48_eq))))))

def box17503_0_gram347 : Tree 11 := .close 54 0x605260816571869086306120631061a990626052a6716571612061a9605275a1a67165716194a674518375a153a864a79276a385518397a174a172a1a37153a850a8a385718387a190a1a371a041403171a4504374a154a174814381a94153a891a851a8748387a184a1a081
private theorem box17503_0_gram347_checked : box17503_0_gram347.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram346_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram347_run (by decide +kernel)

private def box17503_0_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram346_right.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a474a1745354a1438153a851a884a1a381))).map Grid.toRows)
private def box17503_0_gram348_run0 : Option (Grid 11) := box17503_0_gram348_run0Rows.map Grid.ofRows
private theorem box17503_0_gram348_run0_eq : (box17503_0_gram346_right.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a474a1745354a1438153a851a884a1a381)) = box17503_0_gram348_run0 := by decide +kernel

private def box17503_0_gram348_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram348_run0.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a4))).map Grid.toRows)
private def box17503_0_gram348_run8 : Option (Grid 11) := box17503_0_gram348_run8Rows.map Grid.ofRows
private theorem box17503_0_gram348_run8_eq : (box17503_0_gram348_run0.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a4)) = box17503_0_gram348_run8 := by decide +kernel

private def box17503_0_gram348_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram348_run8.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a99276a9749781a25172518731))).map Grid.toRows)
private def box17503_0_gram348_run16 : Option (Grid 11) := box17503_0_gram348_run16Rows.map Grid.ofRows
private theorem box17503_0_gram348_run16_eq : (box17503_0_gram348_run8.bind (run row17503Orientation.signs 8 0x81323281218082302130321021a99276a9749781a25172518731)) = box17503_0_gram348_run16 := by decide +kernel

private def box17503_0_gram348_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram348_run16.bind (run row17503Orientation.signs 5 0x81323281218082302130))).map Grid.toRows)
private def box17503_0_gram348_run24 : Option (Grid 11) := box17503_0_gram348_run24Rows.map Grid.ofRows
private theorem box17503_0_gram348_run24_eq : (box17503_0_gram348_run16.bind (run row17503Orientation.signs 5 0x81323281218082302130)) = box17503_0_gram348_run24 := by decide +kernel

private theorem box17503_0_gram348_run : box17503_0_gram346_right.bind (run row17503Orientation.signs 29 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a474a1745354a1438153a851a884a1a381) = box17503_0_gram348_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a474a1745354a1438153a851a884a1a381 box17503_0_gram348_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a4 box17503_0_gram348_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x81323281218082302130321021a99276a9749781a25172518731 box17503_0_gram348_run16_eq (box17503_0_gram348_run24_eq)))

def box17503_0_gram348 : Tree 11 := .close 29 0x81323281218082302130321021a99276a9749781a2517251873175a851a8518787a387a174a1a37171a474a1745354a1438153a851a884a1a381
private theorem box17503_0_gram348_checked : box17503_0_gram348.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram346_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram348_run (by decide +kernel)

def box17503_0_gram346 : Tree 11 := .split 10 0xa38553a84031908393814381918475a184a1a371 8 10 (-155628454705763) box17503_0_gram347 box17503_0_gram348
private theorem box17503_0_gram346_checked : box17503_0_gram346.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram345_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram346_run box17503_0_gram346_left_eq box17503_0_gram346_right_eq box17503_0_gram347_checked box17503_0_gram348_checked

private def box17503_0_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram345_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1))).map Grid.toRows)
private def box17503_0_gram349_run0 : Option (Grid 11) := box17503_0_gram349_run0Rows.map Grid.ofRows
private theorem box17503_0_gram349_run0_eq : (box17503_0_gram345_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1)) = box17503_0_gram349_run0 := by decide +kernel

private theorem box17503_0_gram349_run : box17503_0_gram345_right.bind (run row17503Orientation.signs 4 0x438191a451a484a1) = box17503_0_gram349_run0 :=
  box17503_0_gram349_run0_eq

private def box17503_0_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram349_run0 0 0 8 10 (-155628454705763) false).map Grid.toRows)
private def box17503_0_gram349_left : Option (Grid 11) := box17503_0_gram349_leftRows.map Grid.ofRows
private theorem box17503_0_gram349_left_eq : splitChild? row17503Orientation.signs box17503_0_gram349_run0 0 0 8 10 (-155628454705763) false = box17503_0_gram349_left := by decide +kernel

private def box17503_0_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram349_run0 0 0 8 10 (-155628454705763) true).map Grid.toRows)
private def box17503_0_gram349_right : Option (Grid 11) := box17503_0_gram349_rightRows.map Grid.ofRows
private theorem box17503_0_gram349_right_eq : splitChild? row17503Orientation.signs box17503_0_gram349_run0 0 0 8 10 (-155628454705763) true = box17503_0_gram349_right := by decide +kernel

private def box17503_0_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram349_left.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1a371a94191a871a47483718387a184a1))).map Grid.toRows)
private def box17503_0_gram350_run0 : Option (Grid 11) := box17503_0_gram350_run0Rows.map Grid.ofRows
private theorem box17503_0_gram350_run0_eq : (box17503_0_gram349_left.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1a371a94191a871a47483718387a184a1)) = box17503_0_gram350_run0 := by decide +kernel

private def box17503_0_gram350_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram350_run0.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1))).map Grid.toRows)
private def box17503_0_gram350_run8 : Option (Grid 11) := box17503_0_gram350_run8Rows.map Grid.ofRows
private theorem box17503_0_gram350_run8_eq : (box17503_0_gram350_run0.bind (run row17503Orientation.signs 8 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1)) = box17503_0_gram350_run8 := by decide +kernel

private def box17503_0_gram350_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram350_run8.bind (run row17503Orientation.signs 7 0x321032a8218782a5a385a27153a8))).map Grid.toRows)
private def box17503_0_gram350_run16 : Option (Grid 11) := box17503_0_gram350_run16Rows.map Grid.ofRows
private theorem box17503_0_gram350_run16_eq : (box17503_0_gram350_run8.bind (run row17503Orientation.signs 7 0x321032a8218782a5a385a27153a8)) = box17503_0_gram350_run16 := by decide +kernel

private theorem box17503_0_gram350_run : box17503_0_gram349_left.bind (run row17503Orientation.signs 23 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1a371a94191a871a47483718387a184a1) = box17503_0_gram350_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1a371a94191a871a47483718387a184a1 box17503_0_gram350_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1 box17503_0_gram350_run8_eq (box17503_0_gram350_run16_eq))

def box17503_0_gram350 : Tree 11 := .close 23 0x321032a8218782a5a385a27153a87296a38571a4718397a187a174a192a1a371a94191a871a47483718387a184a1
private theorem box17503_0_gram350_checked : box17503_0_gram350.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram349_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram350_run (by decide +kernel)

private def box17503_0_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram349_right.bind (run row17503Orientation.signs 8 0xa385745375a154a153a891a851a882a5a381))).map Grid.toRows)
private def box17503_0_gram351_run0 : Option (Grid 11) := box17503_0_gram351_run0Rows.map Grid.ofRows
private theorem box17503_0_gram351_run0_eq : (box17503_0_gram349_right.bind (run row17503Orientation.signs 8 0xa385745375a154a153a891a851a882a5a381)) = box17503_0_gram351_run0 := by decide +kernel

private def box17503_0_gram351_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram351_run0.bind (run row17503Orientation.signs 1 0xa385))).map Grid.toRows)
private def box17503_0_gram351_run8 : Option (Grid 11) := box17503_0_gram351_run8Rows.map Grid.ofRows
private theorem box17503_0_gram351_run8_eq : (box17503_0_gram351_run0.bind (run row17503Orientation.signs 1 0xa385)) = box17503_0_gram351_run8 := by decide +kernel

private theorem box17503_0_gram351_run : box17503_0_gram349_right.bind (run row17503Orientation.signs 9 0xa385745375a154a153a891a851a882a5a381) = box17503_0_gram351_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa385745375a154a153a891a851a882a5a381 box17503_0_gram351_run0_eq (box17503_0_gram351_run8_eq)

private def box17503_0_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram351_run8 0 0 1 8 (131799318781384) false).map Grid.toRows)
private def box17503_0_gram351_left : Option (Grid 11) := box17503_0_gram351_leftRows.map Grid.ofRows
private theorem box17503_0_gram351_left_eq : splitChild? row17503Orientation.signs box17503_0_gram351_run8 0 0 1 8 (131799318781384) false = box17503_0_gram351_left := by decide +kernel

private def box17503_0_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram351_run8 0 0 1 8 (131799318781384) true).map Grid.toRows)
private def box17503_0_gram351_right : Option (Grid 11) := box17503_0_gram351_rightRows.map Grid.ofRows
private theorem box17503_0_gram351_right_eq : splitChild? row17503Orientation.signs box17503_0_gram351_run8 0 0 1 8 (131799318781384) true = box17503_0_gram351_right := by decide +kernel

private def box17503_0_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram351_left.bind (run row17503Orientation.signs 8 0x8731872121a77296a28571a487a397a174a192a1a9817481a38182312180))).map Grid.toRows)
private def box17503_0_gram352_run0 : Option (Grid 11) := box17503_0_gram352_run0Rows.map Grid.ofRows
private theorem box17503_0_gram352_run0_eq : (box17503_0_gram351_left.bind (run row17503Orientation.signs 8 0x8731872121a77296a28571a487a397a174a192a1a9817481a38182312180)) = box17503_0_gram352_run0 := by decide +kernel

private def box17503_0_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram352_run0.bind (run row17503Orientation.signs 7 0x8731872121a77296a28571a487a3))).map Grid.toRows)
private def box17503_0_gram352_run8 : Option (Grid 11) := box17503_0_gram352_run8Rows.map Grid.ofRows
private theorem box17503_0_gram352_run8_eq : (box17503_0_gram352_run0.bind (run row17503Orientation.signs 7 0x8731872121a77296a28571a487a3)) = box17503_0_gram352_run8 := by decide +kernel

private theorem box17503_0_gram352_run : box17503_0_gram351_left.bind (run row17503Orientation.signs 15 0x8731872121a77296a28571a487a397a174a192a1a9817481a38182312180) = box17503_0_gram352_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x8731872121a77296a28571a487a397a174a192a1a9817481a38182312180 box17503_0_gram352_run0_eq (box17503_0_gram352_run8_eq)

def box17503_0_gram352 : Tree 11 := .close 15 0x8731872121a77296a28571a487a397a174a192a1a9817481a38182312180
private theorem box17503_0_gram352_checked : box17503_0_gram352.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram351_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram352_run (by decide +kernel)

private def box17503_0_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram351_right.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a4918474837183954387a184a1a381938143818031))).map Grid.toRows)
private def box17503_0_gram353_run0 : Option (Grid 11) := box17503_0_gram353_run0Rows.map Grid.ofRows
private theorem box17503_0_gram353_run0_eq : (box17503_0_gram351_right.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a4918474837183954387a184a1a381938143818031)) = box17503_0_gram353_run0 := by decide +kernel

private def box17503_0_gram353_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram353_run0.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a491847483))).map Grid.toRows)
private def box17503_0_gram353_run8 : Option (Grid 11) := box17503_0_gram353_run8Rows.map Grid.ofRows
private theorem box17503_0_gram353_run8_eq : (box17503_0_gram353_run0.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a491847483)) = box17503_0_gram353_run8 := by decide +kernel

private def box17503_0_gram353_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram353_run8.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081))).map Grid.toRows)
private def box17503_0_gram353_run16 : Option (Grid 11) := box17503_0_gram353_run16Rows.map Grid.ofRows
private theorem box17503_0_gram353_run16_eq : (box17503_0_gram353_run8.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081)) = box17503_0_gram353_run16 := by decide +kernel

private def box17503_0_gram353_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram353_run16.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a4718395435043))).map Grid.toRows)
private def box17503_0_gram353_run24 : Option (Grid 11) := box17503_0_gram353_run24Rows.map Grid.ofRows
private theorem box17503_0_gram353_run24_eq : (box17503_0_gram353_run16.bind (run row17503Orientation.signs 8 0x715275a1218021505198729671a4718395435043)) = box17503_0_gram353_run24 := by decide +kernel

private def box17503_0_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram353_run24.bind (run row17503Orientation.signs 2 0x715275a1))).map Grid.toRows)
private def box17503_0_gram353_run32 : Option (Grid 11) := box17503_0_gram353_run32Rows.map Grid.ofRows
private theorem box17503_0_gram353_run32_eq : (box17503_0_gram353_run24.bind (run row17503Orientation.signs 2 0x715275a1)) = box17503_0_gram353_run32 := by decide +kernel

private theorem box17503_0_gram353_run : box17503_0_gram351_right.bind (run row17503Orientation.signs 34 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a4918474837183954387a184a1a381938143818031) = box17503_0_gram353_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a4918474837183954387a184a1a381938143818031 box17503_0_gram353_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a491847483 box17503_0_gram353_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081 box17503_0_gram353_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x715275a1218021505198729671a4718395435043 box17503_0_gram353_run24_eq (box17503_0_gram353_run32_eq))))

def box17503_0_gram353 : Tree 11 := .close 34 0x715275a1218021505198729671a471839543504397a187a174a154a192a1938143814081a94153a891a851a8519871a4918474837183954387a184a1a381938143818031
private theorem box17503_0_gram353_checked : box17503_0_gram353.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram351_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram353_run (by decide +kernel)

def box17503_0_gram351 : Tree 11 := .split 9 0xa385745375a154a153a891a851a882a5a381 1 8 (131799318781384) box17503_0_gram352 box17503_0_gram353
private theorem box17503_0_gram351_checked : box17503_0_gram351.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram349_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram351_run box17503_0_gram351_left_eq box17503_0_gram351_right_eq box17503_0_gram352_checked box17503_0_gram353_checked

def box17503_0_gram349 : Tree 11 := .split 4 0x438191a451a484a1 8 10 (-155628454705763) box17503_0_gram350 box17503_0_gram351
private theorem box17503_0_gram349_checked : box17503_0_gram349.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram345_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram349_run box17503_0_gram349_left_eq box17503_0_gram349_right_eq box17503_0_gram350_checked box17503_0_gram351_checked

def box17503_0_gram345 : Tree 11 := .split 4 0x75a851a887a18031 1 10 (103602928984982) box17503_0_gram346 box17503_0_gram349
private theorem box17503_0_gram345_checked : box17503_0_gram345.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram343_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram345_run box17503_0_gram345_left_eq box17503_0_gram345_right_eq box17503_0_gram346_checked box17503_0_gram349_checked

def box17503_0_gram343 : Tree 11 := .split 0 0x0 1 8 (119229662738392) box17503_0_gram344 box17503_0_gram345
private theorem box17503_0_gram343_checked : box17503_0_gram343.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram339_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram343_run box17503_0_gram343_left_eq box17503_0_gram343_right_eq box17503_0_gram344_checked box17503_0_gram345_checked

def box17503_0_gram339 : Tree 11 := .split 1 0x84a1 8 10 (-168634836135958) box17503_0_gram340 box17503_0_gram343
private theorem box17503_0_gram339_checked : box17503_0_gram339.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram338_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram339_run box17503_0_gram339_left_eq box17503_0_gram339_right_eq box17503_0_gram340_checked box17503_0_gram343_checked

private def box17503_0_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram338_right.bind (run row17503Orientation.signs 2 0x938191a4))).map Grid.toRows)
private def box17503_0_gram354_run0 : Option (Grid 11) := box17503_0_gram354_run0Rows.map Grid.ofRows
private theorem box17503_0_gram354_run0_eq : (box17503_0_gram338_right.bind (run row17503Orientation.signs 2 0x938191a4)) = box17503_0_gram354_run0 := by decide +kernel

private theorem box17503_0_gram354_run : box17503_0_gram338_right.bind (run row17503Orientation.signs 2 0x938191a4) = box17503_0_gram354_run0 :=
  box17503_0_gram354_run0_eq

private def box17503_0_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram354_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram354_left : Option (Grid 11) := box17503_0_gram354_leftRows.map Grid.ofRows
private theorem box17503_0_gram354_left_eq : splitChild? row17503Orientation.signs box17503_0_gram354_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram354_left := by decide +kernel

private def box17503_0_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram354_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram354_right : Option (Grid 11) := box17503_0_gram354_rightRows.map Grid.ofRows
private theorem box17503_0_gram354_right_eq : splitChild? row17503Orientation.signs box17503_0_gram354_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram354_right := by decide +kernel

private def box17503_0_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram354_left.bind (run row17503Orientation.signs 8 0x619464a953a8a385a371a941903191a884a1))).map Grid.toRows)
private def box17503_0_gram355_run0 : Option (Grid 11) := box17503_0_gram355_run0Rows.map Grid.ofRows
private theorem box17503_0_gram355_run0_eq : (box17503_0_gram354_left.bind (run row17503Orientation.signs 8 0x619464a953a8a385a371a941903191a884a1)) = box17503_0_gram355_run0 := by decide +kernel

private def box17503_0_gram355_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram355_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_0_gram355_run8 : Option (Grid 11) := box17503_0_gram355_run8Rows.map Grid.ofRows
private theorem box17503_0_gram355_run8_eq : (box17503_0_gram355_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_0_gram355_run8 := by decide +kernel

private theorem box17503_0_gram355_run : box17503_0_gram354_left.bind (run row17503Orientation.signs 9 0x619464a953a8a385a371a941903191a884a1) = box17503_0_gram355_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619464a953a8a385a371a941903191a884a1 box17503_0_gram355_run0_eq (box17503_0_gram355_run8_eq)

private def box17503_0_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram355_run8 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram355_left : Option (Grid 11) := box17503_0_gram355_leftRows.map Grid.ofRows
private theorem box17503_0_gram355_left_eq : splitChild? row17503Orientation.signs box17503_0_gram355_run8 0 0 1 8 (119229662738392) false = box17503_0_gram355_left := by decide +kernel

private def box17503_0_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram355_run8 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram355_right : Option (Grid 11) := box17503_0_gram355_rightRows.map Grid.ofRows
private theorem box17503_0_gram355_right_eq : splitChild? row17503Orientation.signs box17503_0_gram355_run8 0 0 1 8 (119229662738392) true = box17503_0_gram355_right := by decide +kernel

private def box17503_0_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram355_left.bind (run row17503Orientation.signs 8 0x82a5a285a27182717261218061207296718387a192a180312180))).map Grid.toRows)
private def box17503_0_gram356_run0 : Option (Grid 11) := box17503_0_gram356_run0Rows.map Grid.ofRows
private theorem box17503_0_gram356_run0_eq : (box17503_0_gram355_left.bind (run row17503Orientation.signs 8 0x82a5a285a27182717261218061207296718387a192a180312180)) = box17503_0_gram356_run0 := by decide +kernel

private def box17503_0_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram356_run0.bind (run row17503Orientation.signs 5 0x82a5a285a27182717261))).map Grid.toRows)
private def box17503_0_gram356_run8 : Option (Grid 11) := box17503_0_gram356_run8Rows.map Grid.ofRows
private theorem box17503_0_gram356_run8_eq : (box17503_0_gram356_run0.bind (run row17503Orientation.signs 5 0x82a5a285a27182717261)) = box17503_0_gram356_run8 := by decide +kernel

private theorem box17503_0_gram356_run : box17503_0_gram355_left.bind (run row17503Orientation.signs 13 0x82a5a285a27182717261218061207296718387a192a180312180) = box17503_0_gram356_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a5a285a27182717261218061207296718387a192a180312180 box17503_0_gram356_run0_eq (box17503_0_gram356_run8_eq)

def box17503_0_gram356 : Tree 11 := .close 13 0x82a5a285a27182717261218061207296718387a192a180312180
private theorem box17503_0_gram356_checked : box17503_0_gram356.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram355_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram356_run (by decide +kernel)

private def box17503_0_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram355_right.bind (run row17503Orientation.signs 8 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a184a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_0_gram357_run0 : Option (Grid 11) := box17503_0_gram357_run0Rows.map Grid.ofRows
private theorem box17503_0_gram357_run0_eq : (box17503_0_gram355_right.bind (run row17503Orientation.signs 8 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a184a1a981a38193814381a08190818031)) = box17503_0_gram357_run0 := by decide +kernel

private def box17503_0_gram357_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram357_run0.bind (run row17503Orientation.signs 8 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a1))).map Grid.toRows)
private def box17503_0_gram357_run8 : Option (Grid 11) := box17503_0_gram357_run8Rows.map Grid.ofRows
private theorem box17503_0_gram357_run8_eq : (box17503_0_gram357_run0.bind (run row17503Orientation.signs 8 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a1)) = box17503_0_gram357_run8 := by decide +kernel

private def box17503_0_gram357_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram357_run8.bind (run row17503Orientation.signs 8 0x90766084605297a150a140a186716571703161a975a891a8))).map Grid.toRows)
private def box17503_0_gram357_run16 : Option (Grid 11) := box17503_0_gram357_run16Rows.map Grid.ofRows
private theorem box17503_0_gram357_run16_eq : (box17503_0_gram357_run8.bind (run row17503Orientation.signs 8 0x90766084605297a150a140a186716571703161a975a891a8)) = box17503_0_gram357_run16 := by decide +kernel

private def box17503_0_gram357_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram357_run16.bind (run row17503Orientation.signs 4 0x90766084605297a1))).map Grid.toRows)
private def box17503_0_gram357_run24 : Option (Grid 11) := box17503_0_gram357_run24Rows.map Grid.ofRows
private theorem box17503_0_gram357_run24_eq : (box17503_0_gram357_run16.bind (run row17503Orientation.signs 4 0x90766084605297a1)) = box17503_0_gram357_run24 := by decide +kernel

private theorem box17503_0_gram357_run : box17503_0_gram355_right.bind (run row17503Orientation.signs 28 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a184a1a981a38193814381a08190818031) = box17503_0_gram357_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a184a1a981a38193814381a08190818031 box17503_0_gram357_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a1 box17503_0_gram357_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x90766084605297a150a140a186716571703161a975a891a8 box17503_0_gram357_run16_eq (box17503_0_gram357_run24_eq)))

def box17503_0_gram357 : Tree 11 := .close 28 0x90766084605297a150a140a186716571703161a975a891a851a85198a09871a495a37483718387a184a1a981a38193814381a08190818031
private theorem box17503_0_gram357_checked : box17503_0_gram357.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram355_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram357_run (by decide +kernel)

def box17503_0_gram355 : Tree 11 := .split 9 0x619464a953a8a385a371a941903191a884a1 1 8 (119229662738392) box17503_0_gram356 box17503_0_gram357
private theorem box17503_0_gram355_checked : box17503_0_gram355.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram354_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram355_run box17503_0_gram355_left_eq box17503_0_gram355_right_eq box17503_0_gram356_checked box17503_0_gram357_checked

private def box17503_0_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram354_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_0_gram358_run0 : Option (Grid 11) := box17503_0_gram358_run0Rows.map Grid.ofRows
private theorem box17503_0_gram358_run0_eq : (box17503_0_gram354_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_0_gram358_run0 := by decide +kernel

private theorem box17503_0_gram358_run : box17503_0_gram354_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_0_gram358_run0 :=
  box17503_0_gram358_run0_eq

private def box17503_0_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram358_run0 0 0 1 8 (119229662738392) false).map Grid.toRows)
private def box17503_0_gram358_left : Option (Grid 11) := box17503_0_gram358_leftRows.map Grid.ofRows
private theorem box17503_0_gram358_left_eq : splitChild? row17503Orientation.signs box17503_0_gram358_run0 0 0 1 8 (119229662738392) false = box17503_0_gram358_left := by decide +kernel

private def box17503_0_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram358_run0 0 0 1 8 (119229662738392) true).map Grid.toRows)
private def box17503_0_gram358_right : Option (Grid 11) := box17503_0_gram358_rightRows.map Grid.ofRows
private theorem box17503_0_gram358_right_eq : splitChild? row17503Orientation.signs box17503_0_gram358_run0 0 0 1 8 (119229662738392) true = box17503_0_gram358_right := by decide +kernel

private def box17503_0_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram358_left.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a2854381823190312180321084a1a9819381408180312180))).map Grid.toRows)
private def box17503_0_gram359_run0 : Option (Grid 11) := box17503_0_gram359_run0Rows.map Grid.ofRows
private theorem box17503_0_gram359_run0_eq : (box17503_0_gram358_left.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a2854381823190312180321084a1a9819381408180312180)) = box17503_0_gram359_run0 := by decide +kernel

private def box17503_0_gram359_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram359_run0.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a285438182319031))).map Grid.toRows)
private def box17503_0_gram359_run8 : Option (Grid 11) := box17503_0_gram359_run8Rows.map Grid.ofRows
private theorem box17503_0_gram359_run8_eq : (box17503_0_gram359_run0.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a285438182319031)) = box17503_0_gram359_run8 := by decide +kernel

private def box17503_0_gram359_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram359_run8.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231))).map Grid.toRows)
private def box17503_0_gram359_run16 : Option (Grid 11) := box17503_0_gram359_run16Rows.map Grid.ofRows
private theorem box17503_0_gram359_run16_eq : (box17503_0_gram359_run8.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231)) = box17503_0_gram359_run16 := by decide +kernel

private def box17503_0_gram359_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram359_run16.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285))).map Grid.toRows)
private def box17503_0_gram359_run24 : Option (Grid 11) := box17503_0_gram359_run24Rows.map Grid.ofRows
private theorem box17503_0_gram359_run24_eq : (box17503_0_gram359_run16.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285)) = box17503_0_gram359_run24 := by decide +kernel

private def box17503_0_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram359_run24.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a1))).map Grid.toRows)
private def box17503_0_gram359_run32 : Option (Grid 11) := box17503_0_gram359_run32Rows.map Grid.ofRows
private theorem box17503_0_gram359_run32_eq : (box17503_0_gram359_run24.bind (run row17503Orientation.signs 8 0x8064849393a2869260926082a3726072906292a1)) = box17503_0_gram359_run32 := by decide +kernel

private def box17503_0_gram359_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram359_run32.bind (run row17503Orientation.signs 2 0x80648493))).map Grid.toRows)
private def box17503_0_gram359_run40 : Option (Grid 11) := box17503_0_gram359_run40Rows.map Grid.ofRows
private theorem box17503_0_gram359_run40_eq : (box17503_0_gram359_run32.bind (run row17503Orientation.signs 2 0x80648493)) = box17503_0_gram359_run40 := by decide +kernel

private theorem box17503_0_gram359_run : box17503_0_gram358_left.bind (run row17503Orientation.signs 42 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a2854381823190312180321084a1a9819381408180312180) = box17503_0_gram359_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a2854381823190312180321084a1a9819381408180312180 box17503_0_gram359_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a285438182319031 box17503_0_gram359_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231 box17503_0_gram359_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285 box17503_0_gram359_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8064849393a2869260926082a3726072906292a1 box17503_0_gram359_run32_eq (box17503_0_gram359_run40_eq)))))

def box17503_0_gram359 : Tree 11 := .close 42 0x8064849393a2869260926082a3726072906292a172a193819081a941213032107296a285608491a28692976292a172a132818231a3212180321082a5a2854381823190312180321084a1a9819381408180312180
private theorem box17503_0_gram359_checked : box17503_0_gram359.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram358_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram359_run (by decide +kernel)

private def box17503_0_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram358_right.bind (run row17503Orientation.signs 7 0x40317483438191a8718387a184a1))).map Grid.toRows)
private def box17503_0_gram360_run0 : Option (Grid 11) := box17503_0_gram360_run0Rows.map Grid.ofRows
private theorem box17503_0_gram360_run0_eq : (box17503_0_gram358_right.bind (run row17503Orientation.signs 7 0x40317483438191a8718387a184a1)) = box17503_0_gram360_run0 := by decide +kernel

private theorem box17503_0_gram360_run : box17503_0_gram358_right.bind (run row17503Orientation.signs 7 0x40317483438191a8718387a184a1) = box17503_0_gram360_run0 :=
  box17503_0_gram360_run0_eq

private def box17503_0_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram360_run0 0 0 1 10 (129615691845372) false).map Grid.toRows)
private def box17503_0_gram360_left : Option (Grid 11) := box17503_0_gram360_leftRows.map Grid.ofRows
private theorem box17503_0_gram360_left_eq : splitChild? row17503Orientation.signs box17503_0_gram360_run0 0 0 1 10 (129615691845372) false = box17503_0_gram360_left := by decide +kernel

private def box17503_0_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram360_run0 0 0 1 10 (129615691845372) true).map Grid.toRows)
private def box17503_0_gram360_right : Option (Grid 11) := box17503_0_gram360_rightRows.map Grid.ofRows
private theorem box17503_0_gram360_right_eq : splitChild? row17503Orientation.signs box17503_0_gram360_run0 0 0 1 10 (129615691845372) true = box17503_0_gram360_right := by decide +kernel

private def box17503_0_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram360_left.bind (run row17503Orientation.signs 8 0x806460828671873182318721218082a56194a27164a7729671a497a184a174a192a1a941))).map Grid.toRows)
private def box17503_0_gram361_run0 : Option (Grid 11) := box17503_0_gram361_run0Rows.map Grid.ofRows
private theorem box17503_0_gram361_run0_eq : (box17503_0_gram360_left.bind (run row17503Orientation.signs 8 0x806460828671873182318721218082a56194a27164a7729671a497a184a174a192a1a941)) = box17503_0_gram361_run0 := by decide +kernel

private def box17503_0_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram361_run0.bind (run row17503Orientation.signs 8 0x806460828671873182318721218082a56194a271))).map Grid.toRows)
private def box17503_0_gram361_run8 : Option (Grid 11) := box17503_0_gram361_run8Rows.map Grid.ofRows
private theorem box17503_0_gram361_run8_eq : (box17503_0_gram361_run0.bind (run row17503Orientation.signs 8 0x806460828671873182318721218082a56194a271)) = box17503_0_gram361_run8 := by decide +kernel

private def box17503_0_gram361_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram361_run8.bind (run row17503Orientation.signs 2 0x80646082))).map Grid.toRows)
private def box17503_0_gram361_run16 : Option (Grid 11) := box17503_0_gram361_run16Rows.map Grid.ofRows
private theorem box17503_0_gram361_run16_eq : (box17503_0_gram361_run8.bind (run row17503Orientation.signs 2 0x80646082)) = box17503_0_gram361_run16 := by decide +kernel

private theorem box17503_0_gram361_run : box17503_0_gram360_left.bind (run row17503Orientation.signs 18 0x806460828671873182318721218082a56194a27164a7729671a497a184a174a192a1a941) = box17503_0_gram361_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x806460828671873182318721218082a56194a27164a7729671a497a184a174a192a1a941 box17503_0_gram361_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x806460828671873182318721218082a56194a271 box17503_0_gram361_run8_eq (box17503_0_gram361_run16_eq))

def box17503_0_gram361 : Tree 11 := .close 18 0x806460828671873182318721218082a56194a27164a7729671a497a184a174a192a1a941
private theorem box17503_0_gram361_checked : box17503_0_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram360_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram361_run (by decide +kernel)

private def box17503_0_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram360_right.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729695a392a397a19381a371a94153a891a891a471a4718387a174a1a371))).map Grid.toRows)
private def box17503_0_gram362_run0 : Option (Grid 11) := box17503_0_gram362_run0Rows.map Grid.ofRows
private theorem box17503_0_gram362_run0_eq : (box17503_0_gram360_right.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729695a392a397a19381a371a94153a891a891a471a4718387a174a1a371)) = box17503_0_gram362_run0 := by decide +kernel

private def box17503_0_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram362_run0.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729695a392a397a19381a371a941))).map Grid.toRows)
private def box17503_0_gram362_run8 : Option (Grid 11) := box17503_0_gram362_run8Rows.map Grid.ofRows
private theorem box17503_0_gram362_run8_eq : (box17503_0_gram362_run0.bind (run row17503Orientation.signs 8 0x715275a1213032a95198729695a392a397a19381a371a941)) = box17503_0_gram362_run8 := by decide +kernel

private def box17503_0_gram362_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram362_run8.bind (run row17503Orientation.signs 4 0x715275a1213032a9))).map Grid.toRows)
private def box17503_0_gram362_run16 : Option (Grid 11) := box17503_0_gram362_run16Rows.map Grid.ofRows
private theorem box17503_0_gram362_run16_eq : (box17503_0_gram362_run8.bind (run row17503Orientation.signs 4 0x715275a1213032a9)) = box17503_0_gram362_run16 := by decide +kernel

private theorem box17503_0_gram362_run : box17503_0_gram360_right.bind (run row17503Orientation.signs 20 0x715275a1213032a95198729695a392a397a19381a371a94153a891a891a471a4718387a174a1a371) = box17503_0_gram362_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x715275a1213032a95198729695a392a397a19381a371a94153a891a891a471a4718387a174a1a371 box17503_0_gram362_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x715275a1213032a95198729695a392a397a19381a371a941 box17503_0_gram362_run8_eq (box17503_0_gram362_run16_eq))

def box17503_0_gram362 : Tree 11 := .close 20 0x715275a1213032a95198729695a392a397a19381a371a94153a891a891a471a4718387a174a1a371
private theorem box17503_0_gram362_checked : box17503_0_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram360_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram362_run (by decide +kernel)

def box17503_0_gram360 : Tree 11 := .split 7 0x40317483438191a8718387a184a1 1 10 (129615691845372) box17503_0_gram361 box17503_0_gram362
private theorem box17503_0_gram360_checked : box17503_0_gram360.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram358_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram360_run box17503_0_gram360_left_eq box17503_0_gram360_right_eq box17503_0_gram361_checked box17503_0_gram362_checked

def box17503_0_gram358 : Tree 11 := .split 1 0x91a8 1 8 (119229662738392) box17503_0_gram359 box17503_0_gram360
private theorem box17503_0_gram358_checked : box17503_0_gram358.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram354_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram358_run box17503_0_gram358_left_eq box17503_0_gram358_right_eq box17503_0_gram359_checked box17503_0_gram360_checked

def box17503_0_gram354 : Tree 11 := .split 2 0x938191a4 8 10 (-168634836135958) box17503_0_gram355 box17503_0_gram358
private theorem box17503_0_gram354_checked : box17503_0_gram354.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram338_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram354_run box17503_0_gram354_left_eq box17503_0_gram354_right_eq box17503_0_gram355_checked box17503_0_gram358_checked

def box17503_0_gram338 : Tree 11 := .split 1 0x8031 1 10 (116609310415177) box17503_0_gram339 box17503_0_gram354
private theorem box17503_0_gram338_checked : box17503_0_gram338.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram337_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram338_run box17503_0_gram338_left_eq box17503_0_gram338_right_eq box17503_0_gram339_checked box17503_0_gram354_checked

private def box17503_0_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram337_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_0_gram363_run0 : Option (Grid 11) := box17503_0_gram363_run0Rows.map Grid.ofRows
private theorem box17503_0_gram363_run0_eq : (box17503_0_gram337_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_0_gram363_run0 := by decide +kernel

private theorem box17503_0_gram363_run : box17503_0_gram337_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_0_gram363_run0 :=
  box17503_0_gram363_run0_eq

private def box17503_0_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram363_run0 0 0 1 10 (116609310415177) false).map Grid.toRows)
private def box17503_0_gram363_left : Option (Grid 11) := box17503_0_gram363_leftRows.map Grid.ofRows
private theorem box17503_0_gram363_left_eq : splitChild? row17503Orientation.signs box17503_0_gram363_run0 0 0 1 10 (116609310415177) false = box17503_0_gram363_left := by decide +kernel

private def box17503_0_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram363_run0 0 0 1 10 (116609310415177) true).map Grid.toRows)
private def box17503_0_gram363_right : Option (Grid 11) := box17503_0_gram363_rightRows.map Grid.ofRows
private theorem box17503_0_gram363_right_eq : splitChild? row17503Orientation.signs box17503_0_gram363_run0 0 0 1 10 (116609310415177) true = box17503_0_gram363_right := by decide +kernel

private theorem box17503_0_gram364_run : box17503_0_gram363_left.bind (run row17503Orientation.signs 0 0x0) = box17503_0_gram363_left :=
  run_from_zero row17503Orientation.signs 0 box17503_0_gram363_left

private def box17503_0_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram363_left 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram364_left : Option (Grid 11) := box17503_0_gram364_leftRows.map Grid.ofRows
private theorem box17503_0_gram364_left_eq : splitChild? row17503Orientation.signs box17503_0_gram363_left 0 0 8 10 (-168634836135958) false = box17503_0_gram364_left := by decide +kernel

private def box17503_0_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram363_left 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram364_right : Option (Grid 11) := box17503_0_gram364_rightRows.map Grid.ofRows
private theorem box17503_0_gram364_right_eq : splitChild? row17503Orientation.signs box17503_0_gram363_left 0 0 8 10 (-168634836135958) true = box17503_0_gram364_right := by decide +kernel

private def box17503_0_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram364_left.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341a31053a891a8a38587a184a140a1a081))).map Grid.toRows)
private def box17503_0_gram365_run0 : Option (Grid 11) := box17503_0_gram365_run0Rows.map Grid.ofRows
private theorem box17503_0_gram365_run0_eq : (box17503_0_gram364_left.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341a31053a891a8a38587a184a140a1a081)) = box17503_0_gram365_run0 := by decide +kernel

private def box17503_0_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram365_run0.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341))).map Grid.toRows)
private def box17503_0_gram365_run8 : Option (Grid 11) := box17503_0_gram365_run8Rows.map Grid.ofRows
private theorem box17503_0_gram365_run8_eq : (box17503_0_gram365_run0.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341)) = box17503_0_gram365_run8 := by decide +kernel

private def box17503_0_gram365_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram365_run8.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a9))).map Grid.toRows)
private def box17503_0_gram365_run16 : Option (Grid 11) := box17503_0_gram365_run16Rows.map Grid.ofRows
private theorem box17503_0_gram365_run16_eq : (box17503_0_gram365_run8.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a9)) = box17503_0_gram365_run16 := by decide +kernel

private def box17503_0_gram365_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram365_run16.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a46194))).map Grid.toRows)
private def box17503_0_gram365_run24 : Option (Grid 11) := box17503_0_gram365_run24Rows.map Grid.ofRows
private theorem box17503_0_gram365_run24_eq : (box17503_0_gram365_run16.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a46194)) = box17503_0_gram365_run24 := by decide +kernel

private def box17503_0_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram365_run24.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031))).map Grid.toRows)
private def box17503_0_gram365_run32 : Option (Grid 11) := box17503_0_gram365_run32Rows.map Grid.ofRows
private theorem box17503_0_gram365_run32_eq : (box17503_0_gram365_run24.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031)) = box17503_0_gram365_run32 := by decide +kernel

private def box17503_0_gram365_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram365_run32.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8))).map Grid.toRows)
private def box17503_0_gram365_run40 : Option (Grid 11) := box17503_0_gram365_run40Rows.map Grid.ofRows
private theorem box17503_0_gram365_run40_eq : (box17503_0_gram365_run32.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8)) = box17503_0_gram365_run40 := by decide +kernel

private def box17503_0_gram365_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram365_run40.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673))).map Grid.toRows)
private def box17503_0_gram365_run48 : Option (Grid 11) := box17503_0_gram365_run48Rows.map Grid.ofRows
private theorem box17503_0_gram365_run48_eq : (box17503_0_gram365_run40.bind (run row17503Orientation.signs 8 0x65808650652060a95098908595a38673)) = box17503_0_gram365_run48 := by decide +kernel

private theorem box17503_0_gram365_run : box17503_0_gram364_left.bind (run row17503Orientation.signs 56 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341a31053a891a8a38587a184a140a1a081) = box17503_0_gram365_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341a31053a891a8a38587a184a140a1a081 box17503_0_gram365_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341 box17503_0_gram365_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a9 box17503_0_gram365_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a46194 box17503_0_gram365_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031 box17503_0_gram365_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8 box17503_0_gram365_run40_eq (box17503_0_gram365_run48_eq))))))

def box17503_0_gram365 : Tree 11 := .close 56 0x65808650652060a95098908595a38673906250626052a671657163a961a975a8a3876084504354a1a671867187319031403153a851a85198a697a38571a4619495a3718384a174a14391938164a981a961a953a8a385748392a14381a9419341a31053a891a8a38587a184a140a1a081
private theorem box17503_0_gram365_checked : box17503_0_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram364_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram365_run (by decide +kernel)

private def box17503_0_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram364_right.bind (run row17503Orientation.signs 4 0x9031a285938191a8))).map Grid.toRows)
private def box17503_0_gram366_run0 : Option (Grid 11) := box17503_0_gram366_run0Rows.map Grid.ofRows
private theorem box17503_0_gram366_run0_eq : (box17503_0_gram364_right.bind (run row17503Orientation.signs 4 0x9031a285938191a8)) = box17503_0_gram366_run0 := by decide +kernel

private theorem box17503_0_gram366_run : box17503_0_gram364_right.bind (run row17503Orientation.signs 4 0x9031a285938191a8) = box17503_0_gram366_run0 :=
  box17503_0_gram366_run0_eq

private def box17503_0_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram366_run0 0 0 1 8 (169508286910362) false).map Grid.toRows)
private def box17503_0_gram366_left : Option (Grid 11) := box17503_0_gram366_leftRows.map Grid.ofRows
private theorem box17503_0_gram366_left_eq : splitChild? row17503Orientation.signs box17503_0_gram366_run0 0 0 1 8 (169508286910362) false = box17503_0_gram366_left := by decide +kernel

private def box17503_0_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram366_run0 0 0 1 8 (169508286910362) true).map Grid.toRows)
private def box17503_0_gram366_right : Option (Grid 11) := box17503_0_gram366_rightRows.map Grid.ofRows
private theorem box17503_0_gram366_right_eq : splitChild? row17503Orientation.signs box17503_0_gram366_run0 0 0 1 8 (169508286910362) true = box17503_0_gram366_right := by decide +kernel

private def box17503_0_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram366_left.bind (run row17503Orientation.signs 4 0x438184a1a0818031))).map Grid.toRows)
private def box17503_0_gram367_run0 : Option (Grid 11) := box17503_0_gram367_run0Rows.map Grid.ofRows
private theorem box17503_0_gram367_run0_eq : (box17503_0_gram366_left.bind (run row17503Orientation.signs 4 0x438184a1a0818031)) = box17503_0_gram367_run0 := by decide +kernel

private theorem box17503_0_gram367_run : box17503_0_gram366_left.bind (run row17503Orientation.signs 4 0x438184a1a0818031) = box17503_0_gram367_run0 :=
  box17503_0_gram367_run0_eq

private def box17503_0_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram367_run0 0 0 1 10 (103602928984982) false).map Grid.toRows)
private def box17503_0_gram367_left : Option (Grid 11) := box17503_0_gram367_leftRows.map Grid.ofRows
private theorem box17503_0_gram367_left_eq : splitChild? row17503Orientation.signs box17503_0_gram367_run0 0 0 1 10 (103602928984982) false = box17503_0_gram367_left := by decide +kernel

private def box17503_0_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram367_run0 0 0 1 10 (103602928984982) true).map Grid.toRows)
private def box17503_0_gram367_right : Option (Grid 11) := box17503_0_gram367_rightRows.map Grid.ofRows
private theorem box17503_0_gram367_right_eq : splitChild? row17503Orientation.signs box17503_0_gram367_run0 0 0 1 10 (103602928984982) true = box17503_0_gram367_right := by decide +kernel

private def box17503_0_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram367_left.bind (run row17503Orientation.signs 8 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a171a474a1748387a184a192a140a1a941))).map Grid.toRows)
private def box17503_0_gram368_run0 : Option (Grid 11) := box17503_0_gram368_run0Rows.map Grid.ofRows
private theorem box17503_0_gram368_run0_eq : (box17503_0_gram367_left.bind (run row17503Orientation.signs 8 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a171a474a1748387a184a192a140a1a941)) = box17503_0_gram368_run0 := by decide +kernel

private def box17503_0_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram368_run0.bind (run row17503Orientation.signs 8 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a1))).map Grid.toRows)
private def box17503_0_gram368_run8 : Option (Grid 11) := box17503_0_gram368_run8Rows.map Grid.ofRows
private theorem box17503_0_gram368_run8_eq : (box17503_0_gram368_run0.bind (run row17503Orientation.signs 8 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a1)) = box17503_0_gram368_run8 := by decide +kernel

private def box17503_0_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram368_run8.bind (run row17503Orientation.signs 8 0x907660846082978170818671873182318721218082a56194a271))).map Grid.toRows)
private def box17503_0_gram368_run16 : Option (Grid 11) := box17503_0_gram368_run16Rows.map Grid.ofRows
private theorem box17503_0_gram368_run16_eq : (box17503_0_gram368_run8.bind (run row17503Orientation.signs 8 0x907660846082978170818671873182318721218082a56194a271)) = box17503_0_gram368_run16 := by decide +kernel

private def box17503_0_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram368_run16.bind (run row17503Orientation.signs 5 0x90766084608297817081))).map Grid.toRows)
private def box17503_0_gram368_run24 : Option (Grid 11) := box17503_0_gram368_run24Rows.map Grid.ofRows
private theorem box17503_0_gram368_run24_eq : (box17503_0_gram368_run16.bind (run row17503Orientation.signs 5 0x90766084608297817081)) = box17503_0_gram368_run24 := by decide +kernel

private theorem box17503_0_gram368_run : box17503_0_gram367_left.bind (run row17503Orientation.signs 29 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a171a474a1748387a184a192a140a1a941) = box17503_0_gram368_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a171a474a1748387a184a192a140a1a941 box17503_0_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a1 box17503_0_gram368_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x907660846082978170818671873182318721218082a56194a271 box17503_0_gram368_run16_eq (box17503_0_gram368_run24_eq)))

def box17503_0_gram368 : Tree 11 := .close 29 0x907660846082978170818671873182318721218082a56194a27164a7729697a174a1718387a172a190a171a474a1748387a184a192a140a1a941
private theorem box17503_0_gram368_checked : box17503_0_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram367_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram368_run (by decide +kernel)

private def box17503_0_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram367_right.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1a94191a891a471a47483718387a184a1))).map Grid.toRows)
private def box17503_0_gram369_run0 : Option (Grid 11) := box17503_0_gram369_run0Rows.map Grid.ofRows
private theorem box17503_0_gram369_run0_eq : (box17503_0_gram367_right.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1a94191a891a471a47483718387a184a1)) = box17503_0_gram369_run0 := by decide +kernel

private def box17503_0_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram369_run0.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1))).map Grid.toRows)
private def box17503_0_gram369_run8 : Option (Grid 11) := box17503_0_gram369_run8Rows.map Grid.ofRows
private theorem box17503_0_gram369_run8_eq : (box17503_0_gram369_run0.bind (run row17503Orientation.signs 8 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1)) = box17503_0_gram369_run8 := by decide +kernel

private def box17503_0_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram369_run8.bind (run row17503Orientation.signs 6 0x82312180321021a9927682a5))).map Grid.toRows)
private def box17503_0_gram369_run16 : Option (Grid 11) := box17503_0_gram369_run16Rows.map Grid.ofRows
private theorem box17503_0_gram369_run16_eq : (box17503_0_gram369_run8.bind (run row17503Orientation.signs 6 0x82312180321021a9927682a5)) = box17503_0_gram369_run16 := by decide +kernel

private theorem box17503_0_gram369_run : box17503_0_gram367_right.bind (run row17503Orientation.signs 22 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1a94191a891a471a47483718387a184a1) = box17503_0_gram369_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1a94191a891a471a47483718387a184a1 box17503_0_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1 box17503_0_gram369_run8_eq (box17503_0_gram369_run16_eq))

def box17503_0_gram369 : Tree 11 := .close 22 0x82312180321021a9927682a597a172a1a2717296718397a187a192a1a94191a891a471a47483718387a184a1
private theorem box17503_0_gram369_checked : box17503_0_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram367_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram369_run (by decide +kernel)

def box17503_0_gram367 : Tree 11 := .split 4 0x438184a1a0818031 1 10 (103602928984982) box17503_0_gram368 box17503_0_gram369
private theorem box17503_0_gram367_checked : box17503_0_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram366_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram367_run box17503_0_gram367_left_eq box17503_0_gram367_right_eq box17503_0_gram368_checked box17503_0_gram369_checked

private def box17503_0_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram366_right.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310a21091a8748387a184a14381a0818431))).map Grid.toRows)
private def box17503_0_gram370_run0 : Option (Grid 11) := box17503_0_gram370_run0Rows.map Grid.ofRows
private theorem box17503_0_gram370_run0_eq : (box17503_0_gram366_right.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310a21091a8748387a184a14381a0818431)) = box17503_0_gram370_run0 := by decide +kernel

private def box17503_0_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram370_run0.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310))).map Grid.toRows)
private def box17503_0_gram370_run8 : Option (Grid 11) := box17503_0_gram370_run8Rows.map Grid.ofRows
private theorem box17503_0_gram370_run8_eq : (box17503_0_gram370_run0.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310)) = box17503_0_gram370_run8 := by decide +kernel

private def box17503_0_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram370_run8.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a8a38782a5a385a285328561948731))).map Grid.toRows)
private def box17503_0_gram370_run16 : Option (Grid 11) := box17503_0_gram370_run16Rows.map Grid.ofRows
private theorem box17503_0_gram370_run16_eq : (box17503_0_gram370_run8.bind (run row17503Orientation.signs 8 0xa852a27172618231213032a8a38782a5a385a285328561948731)) = box17503_0_gram370_run16 := by decide +kernel

private def box17503_0_gram370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram370_run16.bind (run row17503Orientation.signs 5 0xa852a271726182312130))).map Grid.toRows)
private def box17503_0_gram370_run24 : Option (Grid 11) := box17503_0_gram370_run24Rows.map Grid.ofRows
private theorem box17503_0_gram370_run24_eq : (box17503_0_gram370_run16.bind (run row17503Orientation.signs 5 0xa852a271726182312130)) = box17503_0_gram370_run24 := by decide +kernel

private theorem box17503_0_gram370_run : box17503_0_gram366_right.bind (run row17503Orientation.signs 29 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310a21091a8748387a184a14381a0818431) = box17503_0_gram370_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310a21091a8748387a184a14381a0818431 box17503_0_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310 box17503_0_gram370_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa852a27172618231213032a8a38782a5a385a285328561948731 box17503_0_gram370_run16_eq (box17503_0_gram370_run24_eq)))

def box17503_0_gram370 : Tree 11 := .close 29 0xa852a27172618231213032a8a38782a5a385a28532856194873164a961a953a882a571a474a1a941a310a21091a8748387a184a14381a0818431
private theorem box17503_0_gram370_checked : box17503_0_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram366_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram370_run (by decide +kernel)

def box17503_0_gram366 : Tree 11 := .split 4 0x9031a285938191a8 1 8 (169508286910362) box17503_0_gram367 box17503_0_gram370
private theorem box17503_0_gram366_checked : box17503_0_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram364_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram366_run box17503_0_gram366_left_eq box17503_0_gram366_right_eq box17503_0_gram367_checked box17503_0_gram370_checked

def box17503_0_gram364 : Tree 11 := .split 0 0x0 8 10 (-168634836135958) box17503_0_gram365 box17503_0_gram366
private theorem box17503_0_gram364_checked : box17503_0_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram363_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram364_run box17503_0_gram364_left_eq box17503_0_gram364_right_eq box17503_0_gram365_checked box17503_0_gram366_checked

private def box17503_0_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram363_right.bind (run row17503Orientation.signs 8 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031803184a964a981a961a9a94191a891a4))).map Grid.toRows)
private def box17503_0_gram371_run0 : Option (Grid 11) := box17503_0_gram371_run0Rows.map Grid.ofRows
private theorem box17503_0_gram371_run0_eq : (box17503_0_gram363_right.bind (run row17503Orientation.signs 8 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031803184a964a981a961a9a94191a891a4)) = box17503_0_gram371_run0 := by decide +kernel

private def box17503_0_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram371_run0.bind (run row17503Orientation.signs 8 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031))).map Grid.toRows)
private def box17503_0_gram371_run8 : Option (Grid 11) := box17503_0_gram371_run8Rows.map Grid.ofRows
private theorem box17503_0_gram371_run8_eq : (box17503_0_gram371_run0.bind (run row17503Orientation.signs 8 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031)) = box17503_0_gram371_run8 := by decide +kernel

private def box17503_0_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram371_run8.bind (run row17503Orientation.signs 8 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a310))).map Grid.toRows)
private def box17503_0_gram371_run16 : Option (Grid 11) := box17503_0_gram371_run16Rows.map Grid.ofRows
private theorem box17503_0_gram371_run16_eq : (box17503_0_gram371_run8.bind (run row17503Orientation.signs 8 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a310)) = box17503_0_gram371_run16 := by decide +kernel

private def box17503_0_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram371_run16.bind (run row17503Orientation.signs 6 0x608450a18671519895a387a1))).map Grid.toRows)
private def box17503_0_gram371_run24 : Option (Grid 11) := box17503_0_gram371_run24Rows.map Grid.ofRows
private theorem box17503_0_gram371_run24_eq : (box17503_0_gram371_run16.bind (run row17503Orientation.signs 6 0x608450a18671519895a387a1)) = box17503_0_gram371_run24 := by decide +kernel

private theorem box17503_0_gram371_run : box17503_0_gram363_right.bind (run row17503Orientation.signs 30 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031803184a964a981a961a9a94191a891a4) = box17503_0_gram371_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031803184a964a981a961a9a94191a891a4 box17503_0_gram371_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031 box17503_0_gram371_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a310 box17503_0_gram371_run16_eq (box17503_0_gram371_run24_eq)))

private def box17503_0_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram371_run24 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram371_left : Option (Grid 11) := box17503_0_gram371_leftRows.map Grid.ofRows
private theorem box17503_0_gram371_left_eq : splitChild? row17503Orientation.signs box17503_0_gram371_run24 0 0 8 10 (-168634836135958) false = box17503_0_gram371_left := by decide +kernel

private def box17503_0_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram371_run24 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram371_right : Option (Grid 11) := box17503_0_gram371_rightRows.map Grid.ofRows
private theorem box17503_0_gram371_right_eq : splitChild? row17503Orientation.signs box17503_0_gram371_run24 0 0 8 10 (-168634836135958) true = box17503_0_gram371_right := by decide +kernel

private def box17503_0_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram371_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_0_gram372_run0 : Option (Grid 11) := box17503_0_gram372_run0Rows.map Grid.ofRows
private theorem box17503_0_gram372_run0_eq : (box17503_0_gram371_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_0_gram372_run0 := by decide +kernel

private theorem box17503_0_gram372_run : box17503_0_gram371_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_0_gram372_run0 :=
  box17503_0_gram372_run0_eq

def box17503_0_gram372 : Tree 11 := .close 1 0xa081
private theorem box17503_0_gram372_checked : box17503_0_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram371_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram372_run (by decide +kernel)

private def box17503_0_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram371_right.bind (run row17503Orientation.signs 8 0x8641618084608640863061206310605265715198509890626152605292a1657195a875a8))).map Grid.toRows)
private def box17503_0_gram373_run0 : Option (Grid 11) := box17503_0_gram373_run0Rows.map Grid.ofRows
private theorem box17503_0_gram373_run0_eq : (box17503_0_gram371_right.bind (run row17503Orientation.signs 8 0x8641618084608640863061206310605265715198509890626152605292a1657195a875a8)) = box17503_0_gram373_run0 := by decide +kernel

private def box17503_0_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram373_run0.bind (run row17503Orientation.signs 8 0x8641618084608640863061206310605265715198))).map Grid.toRows)
private def box17503_0_gram373_run8 : Option (Grid 11) := box17503_0_gram373_run8Rows.map Grid.ofRows
private theorem box17503_0_gram373_run8_eq : (box17503_0_gram373_run0.bind (run row17503Orientation.signs 8 0x8641618084608640863061206310605265715198)) = box17503_0_gram373_run8 := by decide +kernel

private def box17503_0_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram373_run8.bind (run row17503Orientation.signs 2 0x86416180))).map Grid.toRows)
private def box17503_0_gram373_run16 : Option (Grid 11) := box17503_0_gram373_run16Rows.map Grid.ofRows
private theorem box17503_0_gram373_run16_eq : (box17503_0_gram373_run8.bind (run row17503Orientation.signs 2 0x86416180)) = box17503_0_gram373_run16 := by decide +kernel

private theorem box17503_0_gram373_run : box17503_0_gram371_right.bind (run row17503Orientation.signs 18 0x8641618084608640863061206310605265715198509890626152605292a1657195a875a8) = box17503_0_gram373_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x8641618084608640863061206310605265715198509890626152605292a1657195a875a8 box17503_0_gram373_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x8641618084608640863061206310605265715198 box17503_0_gram373_run8_eq (box17503_0_gram373_run16_eq))

def box17503_0_gram373 : Tree 11 := .close 18 0x8641618084608640863061206310605265715198509890626152605292a1657195a875a8
private theorem box17503_0_gram373_checked : box17503_0_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram371_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram373_run (by decide +kernel)

def box17503_0_gram371 : Tree 11 := .split 30 0x608450a18671519895a387a153a8a38571a474a153a8a3854031a31061947483718387a143919381a0819031803184a964a981a961a9a94191a891a4 8 10 (-168634836135958) box17503_0_gram372 box17503_0_gram373
private theorem box17503_0_gram371_checked : box17503_0_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram363_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram371_run box17503_0_gram371_left_eq box17503_0_gram371_right_eq box17503_0_gram372_checked box17503_0_gram373_checked

def box17503_0_gram363 : Tree 11 := .split 1 0x8431 1 10 (116609310415177) box17503_0_gram364 box17503_0_gram371
private theorem box17503_0_gram363_checked : box17503_0_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram337_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram363_run box17503_0_gram363_left_eq box17503_0_gram363_right_eq box17503_0_gram364_checked box17503_0_gram371_checked

def box17503_0_gram337 : Tree 11 := .split 6 0x82a5a28582a5a28582a5a285 1 8 (144368974824377) box17503_0_gram338 box17503_0_gram363
theorem box17503_0_gram337_checked : box17503_0_gram337.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram336_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram337_run box17503_0_gram337_left_eq box17503_0_gram337_right_eq box17503_0_gram338_checked box17503_0_gram363_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
