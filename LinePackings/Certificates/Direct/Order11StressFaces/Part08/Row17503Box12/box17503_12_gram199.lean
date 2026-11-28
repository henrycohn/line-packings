module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram198_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_12_gram199_run0 : Option (Grid 11) := box17503_12_gram199_run0Rows.map Grid.ofRows
private theorem box17503_12_gram199_run0_eq : (box17503_12_gram198_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_12_gram199_run0 := by decide +kernel

private theorem box17503_12_gram199_run : box17503_12_gram198_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_12_gram199_run0 :=
  box17503_12_gram199_run0_eq

private def box17503_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram199_run0 0 0 1 8 (127412003606019) false).map Grid.toRows)
private def box17503_12_gram199_left : Option (Grid 11) := box17503_12_gram199_leftRows.map Grid.ofRows
private theorem box17503_12_gram199_left_eq : splitChild? row17503Orientation.signs box17503_12_gram199_run0 0 0 1 8 (127412003606019) false = box17503_12_gram199_left := by decide +kernel

private def box17503_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram199_run0 0 0 1 8 (127412003606019) true).map Grid.toRows)
private def box17503_12_gram199_right : Option (Grid 11) := box17503_12_gram199_rightRows.map Grid.ofRows
private theorem box17503_12_gram199_right_eq : splitChild? row17503Orientation.signs box17503_12_gram199_run0 0 0 1 8 (127412003606019) true = box17503_12_gram199_right := by decide +kernel

private def box17503_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram199_left.bind (run row17503Orientation.signs 8 0x90a17481a041904184a1a981a08140818031))).map Grid.toRows)
private def box17503_12_gram200_run0 : Option (Grid 11) := box17503_12_gram200_run0Rows.map Grid.ofRows
private theorem box17503_12_gram200_run0_eq : (box17503_12_gram199_left.bind (run row17503Orientation.signs 8 0x90a17481a041904184a1a981a08140818031)) = box17503_12_gram200_run0 := by decide +kernel

private def box17503_12_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram200_run0.bind (run row17503Orientation.signs 1 0x90a1))).map Grid.toRows)
private def box17503_12_gram200_run8 : Option (Grid 11) := box17503_12_gram200_run8Rows.map Grid.ofRows
private theorem box17503_12_gram200_run8_eq : (box17503_12_gram200_run0.bind (run row17503Orientation.signs 1 0x90a1)) = box17503_12_gram200_run8 := by decide +kernel

private theorem box17503_12_gram200_run : box17503_12_gram199_left.bind (run row17503Orientation.signs 9 0x90a17481a041904184a1a981a08140818031) = box17503_12_gram200_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x90a17481a041904184a1a981a08140818031 box17503_12_gram200_run0_eq (box17503_12_gram200_run8_eq)

private def box17503_12_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram200_run8 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram200_left : Option (Grid 11) := box17503_12_gram200_leftRows.map Grid.ofRows
private theorem box17503_12_gram200_left_eq : splitChild? row17503Orientation.signs box17503_12_gram200_run8 0 0 1 10 (87961694398547) false = box17503_12_gram200_left := by decide +kernel

private def box17503_12_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram200_run8 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram200_right : Option (Grid 11) := box17503_12_gram200_rightRows.map Grid.ofRows
private theorem box17503_12_gram200_right_eq : splitChild? row17503Orientation.signs box17503_12_gram200_run8 0 0 1 10 (87961694398547) true = box17503_12_gram200_right := by decide +kernel

private def box17503_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram200_left.bind (run row17503Orientation.signs 2 0x97a1a041))).map Grid.toRows)
private def box17503_12_gram201_run0 : Option (Grid 11) := box17503_12_gram201_run0Rows.map Grid.ofRows
private theorem box17503_12_gram201_run0_eq : (box17503_12_gram200_left.bind (run row17503Orientation.signs 2 0x97a1a041)) = box17503_12_gram201_run0 := by decide +kernel

private theorem box17503_12_gram201_run : box17503_12_gram200_left.bind (run row17503Orientation.signs 2 0x97a1a041) = box17503_12_gram201_run0 :=
  box17503_12_gram201_run0_eq

private def box17503_12_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram201_run0 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram201_left : Option (Grid 11) := box17503_12_gram201_leftRows.map Grid.ofRows
private theorem box17503_12_gram201_left_eq : splitChild? row17503Orientation.signs box17503_12_gram201_run0 0 0 8 10 (-187378836967209) false = box17503_12_gram201_left := by decide +kernel

private def box17503_12_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram201_run0 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram201_right : Option (Grid 11) := box17503_12_gram201_rightRows.map Grid.ofRows
private theorem box17503_12_gram201_right_eq : splitChild? row17503Orientation.signs box17503_12_gram201_run0 0 0 8 10 (-187378836967209) true = box17503_12_gram201_right := by decide +kernel

private def box17503_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram201_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a1218064a997a142a021a0a980718387a184a190a1a081a980))).map Grid.toRows)
private def box17503_12_gram202_run0 : Option (Grid 11) := box17503_12_gram202_run0Rows.map Grid.ofRows
private theorem box17503_12_gram202_run0_eq : (box17503_12_gram201_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a1218064a997a142a021a0a980718387a184a190a1a081a980)) = box17503_12_gram202_run0 := by decide +kernel

private def box17503_12_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram202_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a1218064a997a142a0))).map Grid.toRows)
private def box17503_12_gram202_run8 : Option (Grid 11) := box17503_12_gram202_run8Rows.map Grid.ofRows
private theorem box17503_12_gram202_run8_eq : (box17503_12_gram202_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296429692a1218064a997a142a0)) = box17503_12_gram202_run8 := by decide +kernel

private def box17503_12_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram202_run8.bind (run row17503Orientation.signs 3 0xa852a2712180))).map Grid.toRows)
private def box17503_12_gram202_run16 : Option (Grid 11) := box17503_12_gram202_run16Rows.map Grid.ofRows
private theorem box17503_12_gram202_run16_eq : (box17503_12_gram202_run8.bind (run row17503Orientation.signs 3 0xa852a2712180)) = box17503_12_gram202_run16 := by decide +kernel

private theorem box17503_12_gram202_run : box17503_12_gram201_left.bind (run row17503Orientation.signs 19 0xa852a271218082407296429692a1218064a997a142a021a0a980718387a184a190a1a081a980) = box17503_12_gram202_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a271218082407296429692a1218064a997a142a021a0a980718387a184a190a1a081a980 box17503_12_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a271218082407296429692a1218064a997a142a0 box17503_12_gram202_run8_eq (box17503_12_gram202_run16_eq))

def box17503_12_gram202 : Tree 11 := .close 19 0xa852a271218082407296429692a1218064a997a142a021a0a980718387a184a190a1a081a980
private theorem box17503_12_gram202_checked : box17503_12_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram201_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram202_run (by decide +kernel)

private def box17503_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram201_right.bind (run row17503Orientation.signs 8 0x51a8518353a8a980a31090a1a381a081))).map Grid.toRows)
private def box17503_12_gram203_run0 : Option (Grid 11) := box17503_12_gram203_run0Rows.map Grid.ofRows
private theorem box17503_12_gram203_run0_eq : (box17503_12_gram201_right.bind (run row17503Orientation.signs 8 0x51a8518353a8a980a31090a1a381a081)) = box17503_12_gram203_run0 := by decide +kernel

private theorem box17503_12_gram203_run : box17503_12_gram201_right.bind (run row17503Orientation.signs 8 0x51a8518353a8a980a31090a1a381a081) = box17503_12_gram203_run0 :=
  box17503_12_gram203_run0_eq

private def box17503_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram203_run0 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram203_left : Option (Grid 11) := box17503_12_gram203_leftRows.map Grid.ofRows
private theorem box17503_12_gram203_left_eq : splitChild? row17503Orientation.signs box17503_12_gram203_run0 0 0 1 8 (115346340908974) false = box17503_12_gram203_left := by decide +kernel

private def box17503_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram203_run0 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram203_right : Option (Grid 11) := box17503_12_gram203_rightRows.map Grid.ofRows
private theorem box17503_12_gram203_right_eq : splitChild? row17503Orientation.signs box17503_12_gram203_run0 0 0 1 8 (115346340908974) true = box17503_12_gram203_right := by decide +kernel

private def box17503_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram203_left.bind (run row17503Orientation.signs 8 0xa052a271218050a87296927682a592a172a1a081a25180312180))).map Grid.toRows)
private def box17503_12_gram204_run0 : Option (Grid 11) := box17503_12_gram204_run0Rows.map Grid.ofRows
private theorem box17503_12_gram204_run0_eq : (box17503_12_gram203_left.bind (run row17503Orientation.signs 8 0xa052a271218050a87296927682a592a172a1a081a25180312180)) = box17503_12_gram204_run0 := by decide +kernel

private def box17503_12_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram204_run0.bind (run row17503Orientation.signs 5 0xa052a271218050a87296))).map Grid.toRows)
private def box17503_12_gram204_run8 : Option (Grid 11) := box17503_12_gram204_run8Rows.map Grid.ofRows
private theorem box17503_12_gram204_run8_eq : (box17503_12_gram204_run0.bind (run row17503Orientation.signs 5 0xa052a271218050a87296)) = box17503_12_gram204_run8 := by decide +kernel

private theorem box17503_12_gram204_run : box17503_12_gram203_left.bind (run row17503Orientation.signs 13 0xa052a271218050a87296927682a592a172a1a081a25180312180) = box17503_12_gram204_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa052a271218050a87296927682a592a172a1a081a25180312180 box17503_12_gram204_run0_eq (box17503_12_gram204_run8_eq)

def box17503_12_gram204 : Tree 11 := .close 13 0xa052a271218050a87296927682a592a172a1a081a25180312180
private theorem box17503_12_gram204_checked : box17503_12_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram203_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram204_run (by decide +kernel)

private def box17503_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram203_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251a9802180215051a850a8718387a1a08190818031))).map Grid.toRows)
private def box17503_12_gram205_run0 : Option (Grid 11) := box17503_12_gram205_run0Rows.map Grid.ofRows
private theorem box17503_12_gram205_run0_eq : (box17503_12_gram203_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251a9802180215051a850a8718387a1a08190818031)) = box17503_12_gram205_run0 := by decide +kernel

private def box17503_12_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram205_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251a9802180))).map Grid.toRows)
private def box17503_12_gram205_run8 : Option (Grid 11) := box17503_12_gram205_run8Rows.map Grid.ofRows
private theorem box17503_12_gram205_run8_eq : (box17503_12_gram205_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251a9802180)) = box17503_12_gram205_run8 := by decide +kernel

private def box17503_12_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram205_run8.bind (run row17503Orientation.signs 2 0x21a921a7))).map Grid.toRows)
private def box17503_12_gram205_run16 : Option (Grid 11) := box17503_12_gram205_run16Rows.map Grid.ofRows
private theorem box17503_12_gram205_run16_eq : (box17503_12_gram205_run8.bind (run row17503Orientation.signs 2 0x21a921a7)) = box17503_12_gram205_run16 := by decide +kernel

private theorem box17503_12_gram205_run : box17503_12_gram203_right.bind (run row17503Orientation.signs 18 0x21a921a77296927697a192a172a1a251a9802180215051a850a8718387a1a08190818031) = box17503_12_gram205_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a921a77296927697a192a172a1a251a9802180215051a850a8718387a1a08190818031 box17503_12_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a921a77296927697a192a172a1a251a9802180 box17503_12_gram205_run8_eq (box17503_12_gram205_run16_eq))

def box17503_12_gram205 : Tree 11 := .close 18 0x21a921a77296927697a192a172a1a251a9802180215051a850a8718387a1a08190818031
private theorem box17503_12_gram205_checked : box17503_12_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram203_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram205_run (by decide +kernel)

def box17503_12_gram203 : Tree 11 := .split 8 0x51a8518353a8a980a31090a1a381a081 1 8 (115346340908974) box17503_12_gram204 box17503_12_gram205
private theorem box17503_12_gram203_checked : box17503_12_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram201_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram203_run box17503_12_gram203_left_eq box17503_12_gram203_right_eq box17503_12_gram204_checked box17503_12_gram205_checked

def box17503_12_gram201 : Tree 11 := .split 2 0x97a1a041 8 10 (-187378836967209) box17503_12_gram202 box17503_12_gram203
private theorem box17503_12_gram201_checked : box17503_12_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram200_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram201_run box17503_12_gram201_left_eq box17503_12_gram201_right_eq box17503_12_gram202_checked box17503_12_gram203_checked

private def box17503_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram200_right.bind (run row17503Orientation.signs 8 0x64a9a98097a174a1908191a891a4718387a184a1a081))).map Grid.toRows)
private def box17503_12_gram206_run0 : Option (Grid 11) := box17503_12_gram206_run0Rows.map Grid.ofRows
private theorem box17503_12_gram206_run0_eq : (box17503_12_gram200_right.bind (run row17503Orientation.signs 8 0x64a9a98097a174a1908191a891a4718387a184a1a081)) = box17503_12_gram206_run0 := by decide +kernel

private def box17503_12_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram206_run0.bind (run row17503Orientation.signs 3 0x64a9a98097a1))).map Grid.toRows)
private def box17503_12_gram206_run8 : Option (Grid 11) := box17503_12_gram206_run8Rows.map Grid.ofRows
private theorem box17503_12_gram206_run8_eq : (box17503_12_gram206_run0.bind (run row17503Orientation.signs 3 0x64a9a98097a1)) = box17503_12_gram206_run8 := by decide +kernel

private theorem box17503_12_gram206_run : box17503_12_gram200_right.bind (run row17503Orientation.signs 11 0x64a9a98097a174a1908191a891a4718387a184a1a081) = box17503_12_gram206_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x64a9a98097a174a1908191a891a4718387a184a1a081 box17503_12_gram206_run0_eq (box17503_12_gram206_run8_eq)

private def box17503_12_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram206_run8 0 0 8 10 (-187378836967209) false).map Grid.toRows)
private def box17503_12_gram206_left : Option (Grid 11) := box17503_12_gram206_leftRows.map Grid.ofRows
private theorem box17503_12_gram206_left_eq : splitChild? row17503Orientation.signs box17503_12_gram206_run8 0 0 8 10 (-187378836967209) false = box17503_12_gram206_left := by decide +kernel

private def box17503_12_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram206_run8 0 0 8 10 (-187378836967209) true).map Grid.toRows)
private def box17503_12_gram206_right : Option (Grid 11) := box17503_12_gram206_rightRows.map Grid.ofRows
private theorem box17503_12_gram206_right_eq : splitChild? row17503Orientation.signs box17503_12_gram206_run8 0 0 8 10 (-187378836967209) true = box17503_12_gram206_right := by decide +kernel

private def box17503_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram206_left.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8a384718387a184a1a3814381a081a980))).map Grid.toRows)
private def box17503_12_gram207_run0 : Option (Grid 11) := box17503_12_gram207_run0Rows.map Grid.ofRows
private theorem box17503_12_gram207_run0_eq : (box17503_12_gram206_left.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8a384718387a184a1a3814381a081a980)) = box17503_12_gram207_run0 := by decide +kernel

private def box17503_12_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram207_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8))).map Grid.toRows)
private def box17503_12_gram207_run8 : Option (Grid 11) := box17503_12_gram207_run8Rows.map Grid.ofRows
private theorem box17503_12_gram207_run8_eq : (box17503_12_gram207_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8)) = box17503_12_gram207_run8 := by decide +kernel

private def box17503_12_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram207_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a1))).map Grid.toRows)
private def box17503_12_gram207_run16 : Option (Grid 11) := box17503_12_gram207_run16Rows.map Grid.ofRows
private theorem box17503_12_gram207_run16_eq : (box17503_12_gram207_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a1)) = box17503_12_gram207_run16 := by decide +kernel

private def box17503_12_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram207_run16.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180))).map Grid.toRows)
private def box17503_12_gram207_run24 : Option (Grid 11) := box17503_12_gram207_run24Rows.map Grid.ofRows
private theorem box17503_12_gram207_run24_eq : (box17503_12_gram207_run16.bind (run row17503Orientation.signs 8 0x8420427682a5a2858243a271726172512180)) = box17503_12_gram207_run24 := by decide +kernel

private def box17503_12_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram207_run24.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_12_gram207_run32 : Option (Grid 11) := box17503_12_gram207_run32Rows.map Grid.ofRows
private theorem box17503_12_gram207_run32_eq : (box17503_12_gram207_run24.bind (run row17503Orientation.signs 1 0x8420)) = box17503_12_gram207_run32 := by decide +kernel

private theorem box17503_12_gram207_run : box17503_12_gram206_left.bind (run row17503Orientation.signs 33 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8a384718387a184a1a3814381a081a980) = box17503_12_gram207_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8a384718387a184a1a3814381a081a980 box17503_12_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8 box17503_12_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a1 box17503_12_gram207_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x8420427682a5a2858243a271726172512180 box17503_12_gram207_run24_eq (box17503_12_gram207_run32_eq))))

def box17503_12_gram207 : Tree 11 := .close 33 0x8420427682a5a2858243a271726172512180321061a9729642966194518397a174a192a142a021a064a975a853a891a851a8a384718387a184a1a3814381a081a980
private theorem box17503_12_gram207_checked : box17503_12_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram207_run (by decide +kernel)

private def box17503_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram206_right.bind (run row17503Orientation.signs 8 0xa385a285518353a882a5a38553a8a385a381))).map Grid.toRows)
private def box17503_12_gram208_run0 : Option (Grid 11) := box17503_12_gram208_run0Rows.map Grid.ofRows
private theorem box17503_12_gram208_run0_eq : (box17503_12_gram206_right.bind (run row17503Orientation.signs 8 0xa385a285518353a882a5a38553a8a385a381)) = box17503_12_gram208_run0 := by decide +kernel

private def box17503_12_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram208_run0.bind (run row17503Orientation.signs 1 0xa385))).map Grid.toRows)
private def box17503_12_gram208_run8 : Option (Grid 11) := box17503_12_gram208_run8Rows.map Grid.ofRows
private theorem box17503_12_gram208_run8_eq : (box17503_12_gram208_run0.bind (run row17503Orientation.signs 1 0xa385)) = box17503_12_gram208_run8 := by decide +kernel

private theorem box17503_12_gram208_run : box17503_12_gram206_right.bind (run row17503Orientation.signs 9 0xa385a285518353a882a5a38553a8a385a381) = box17503_12_gram208_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa385a285518353a882a5a38553a8a385a381 box17503_12_gram208_run0_eq (box17503_12_gram208_run8_eq)

private def box17503_12_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram208_run8 0 0 1 8 (115346340908974) false).map Grid.toRows)
private def box17503_12_gram208_left : Option (Grid 11) := box17503_12_gram208_leftRows.map Grid.ofRows
private theorem box17503_12_gram208_left_eq : splitChild? row17503Orientation.signs box17503_12_gram208_run8 0 0 1 8 (115346340908974) false = box17503_12_gram208_left := by decide +kernel

private def box17503_12_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram208_run8 0 0 1 8 (115346340908974) true).map Grid.toRows)
private def box17503_12_gram208_right : Option (Grid 11) := box17503_12_gram208_rightRows.map Grid.ofRows
private theorem box17503_12_gram208_right_eq : splitChild? row17503Orientation.signs box17503_12_gram208_run8 0 0 1 8 (115346340908974) true = box17503_12_gram208_right := by decide +kernel

private def box17503_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram208_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a87296429684a192a19081408180312180))).map Grid.toRows)
private def box17503_12_gram209_run0 : Option (Grid 11) := box17503_12_gram209_run0Rows.map Grid.ofRows
private theorem box17503_12_gram209_run0_eq : (box17503_12_gram208_left.bind (run row17503Orientation.signs 8 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a87296429684a192a19081408180312180)) = box17503_12_gram209_run0 := by decide +kernel

private def box17503_12_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram209_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a8))).map Grid.toRows)
private def box17503_12_gram209_run8 : Option (Grid 11) := box17503_12_gram209_run8Rows.map Grid.ofRows
private theorem box17503_12_gram209_run8_eq : (box17503_12_gram209_run0.bind (run row17503Orientation.signs 8 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a8)) = box17503_12_gram209_run8 := by decide +kernel

private def box17503_12_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram209_run8.bind (run row17503Orientation.signs 8 0xa852a271218082407296427682a5a285976292a1))).map Grid.toRows)
private def box17503_12_gram209_run16 : Option (Grid 11) := box17503_12_gram209_run16Rows.map Grid.ofRows
private theorem box17503_12_gram209_run16_eq : (box17503_12_gram209_run8.bind (run row17503Orientation.signs 8 0xa852a271218082407296427682a5a285976292a1)) = box17503_12_gram209_run16 := by decide +kernel

private def box17503_12_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram209_run16.bind (run row17503Orientation.signs 2 0xa852a271))).map Grid.toRows)
private def box17503_12_gram209_run24 : Option (Grid 11) := box17503_12_gram209_run24Rows.map Grid.ofRows
private theorem box17503_12_gram209_run24_eq : (box17503_12_gram209_run16.bind (run row17503Orientation.signs 2 0xa852a271)) = box17503_12_gram209_run24 := by decide +kernel

private theorem box17503_12_gram209_run : box17503_12_gram208_left.bind (run row17503Orientation.signs 26 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a87296429684a192a19081408180312180) = box17503_12_gram209_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a87296429684a192a19081408180312180 box17503_12_gram209_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a8 box17503_12_gram209_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa852a271218082407296427682a5a285976292a1 box17503_12_gram209_run16_eq (box17503_12_gram209_run24_eq)))

def box17503_12_gram209 : Tree 11 := .close 26 0xa852a271218082407296427682a5a285976292a172a1a251a980428021808240421051a87296429684a192a19081408180312180
private theorem box17503_12_gram209_checked : box17503_12_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram208_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram209_run (by decide +kernel)

private def box17503_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram208_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a851a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_12_gram210_run0 : Option (Grid 11) := box17503_12_gram210_run0Rows.map Grid.ofRows
private theorem box17503_12_gram210_run0_eq : (box17503_12_gram208_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a851a8718387a184a1a381a08190818031)) = box17503_12_gram210_run0 := by decide +kernel

private def box17503_12_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram210_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a8))).map Grid.toRows)
private def box17503_12_gram210_run8 : Option (Grid 11) := box17503_12_gram210_run8Rows.map Grid.ofRows
private theorem box17503_12_gram210_run8_eq : (box17503_12_gram210_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a8)) = box17503_12_gram210_run8 := by decide +kernel

private def box17503_12_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram210_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a3855183))).map Grid.toRows)
private def box17503_12_gram210_run16 : Option (Grid 11) := box17503_12_gram210_run16Rows.map Grid.ofRows
private theorem box17503_12_gram210_run16_eq : (box17503_12_gram210_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a3855183)) = box17503_12_gram210_run16 := by decide +kernel

private def box17503_12_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram210_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a251))).map Grid.toRows)
private def box17503_12_gram210_run24 : Option (Grid 11) := box17503_12_gram210_run24Rows.map Grid.ofRows
private theorem box17503_12_gram210_run24_eq : (box17503_12_gram210_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a251)) = box17503_12_gram210_run24 := by decide +kernel

private def box17503_12_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram210_run24.bind (run row17503Orientation.signs 5 0x321021a932a821a77296))).map Grid.toRows)
private def box17503_12_gram210_run32 : Option (Grid 11) := box17503_12_gram210_run32Rows.map Grid.ofRows
private theorem box17503_12_gram210_run32_eq : (box17503_12_gram210_run24.bind (run row17503Orientation.signs 5 0x321021a932a821a77296)) = box17503_12_gram210_run32 := by decide +kernel

private theorem box17503_12_gram210_run : box17503_12_gram208_right.bind (run row17503Orientation.signs 37 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a851a8718387a184a1a381a08190818031) = box17503_12_gram210_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a851a8718387a184a1a381a08190818031 box17503_12_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a8 box17503_12_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a3855183 box17503_12_gram210_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a932a821a77296927682a5a385a285824392a1a271a251 box17503_12_gram210_run24_eq (box17503_12_gram210_run32_eq))))

def box17503_12_gram210 : Tree 11 := .close 37 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321053a872964296a385518397a175a192a1438142a021a0a98053a851a8718387a184a1a381a08190818031
private theorem box17503_12_gram210_checked : box17503_12_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram208_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram210_run (by decide +kernel)

def box17503_12_gram208 : Tree 11 := .split 9 0xa385a285518353a882a5a38553a8a385a381 1 8 (115346340908974) box17503_12_gram209 box17503_12_gram210
private theorem box17503_12_gram208_checked : box17503_12_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram206_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram208_run box17503_12_gram208_left_eq box17503_12_gram208_right_eq box17503_12_gram209_checked box17503_12_gram210_checked

def box17503_12_gram206 : Tree 11 := .split 11 0x64a9a98097a174a1908191a891a4718387a184a1a081 8 10 (-187378836967209) box17503_12_gram207 box17503_12_gram208
private theorem box17503_12_gram206_checked : box17503_12_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram200_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram206_run box17503_12_gram206_left_eq box17503_12_gram206_right_eq box17503_12_gram207_checked box17503_12_gram208_checked

def box17503_12_gram200 : Tree 11 := .split 9 0x90a17481a041904184a1a981a08140818031 1 10 (87961694398547) box17503_12_gram201 box17503_12_gram206
private theorem box17503_12_gram200_checked : box17503_12_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram199_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram200_run box17503_12_gram200_left_eq box17503_12_gram200_right_eq box17503_12_gram201_checked box17503_12_gram206_checked

private def box17503_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram199_right.bind (run row17503Orientation.signs 8 0x9081a041403190a1438191a874837183908387a184a1a98193814381a0818031))).map Grid.toRows)
private def box17503_12_gram211_run0 : Option (Grid 11) := box17503_12_gram211_run0Rows.map Grid.ofRows
private theorem box17503_12_gram211_run0_eq : (box17503_12_gram199_right.bind (run row17503Orientation.signs 8 0x9081a041403190a1438191a874837183908387a184a1a98193814381a0818031)) = box17503_12_gram211_run0 := by decide +kernel

private def box17503_12_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram211_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a1438191a874837183))).map Grid.toRows)
private def box17503_12_gram211_run8 : Option (Grid 11) := box17503_12_gram211_run8Rows.map Grid.ofRows
private theorem box17503_12_gram211_run8_eq : (box17503_12_gram211_run0.bind (run row17503Orientation.signs 8 0x9081a041403190a1438191a874837183)) = box17503_12_gram211_run8 := by decide +kernel

private theorem box17503_12_gram211_run : box17503_12_gram199_right.bind (run row17503Orientation.signs 16 0x9081a041403190a1438191a874837183908387a184a1a98193814381a0818031) = box17503_12_gram211_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9081a041403190a1438191a874837183908387a184a1a98193814381a0818031 box17503_12_gram211_run0_eq (box17503_12_gram211_run8_eq)

private def box17503_12_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram211_run8 0 0 1 10 (87961694398547) false).map Grid.toRows)
private def box17503_12_gram211_left : Option (Grid 11) := box17503_12_gram211_leftRows.map Grid.ofRows
private theorem box17503_12_gram211_left_eq : splitChild? row17503Orientation.signs box17503_12_gram211_run8 0 0 1 10 (87961694398547) false = box17503_12_gram211_left := by decide +kernel

private def box17503_12_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram211_run8 0 0 1 10 (87961694398547) true).map Grid.toRows)
private def box17503_12_gram211_right : Option (Grid 11) := box17503_12_gram211_rightRows.map Grid.ofRows
private theorem box17503_12_gram211_right_eq : splitChild? row17503Orientation.signs box17503_12_gram211_run8 0 0 1 10 (87961694398547) true = box17503_12_gram211_right := by decide +kernel

private def box17503_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram211_left.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a1438121a0a98064a797a184a174a140a1a041))).map Grid.toRows)
private def box17503_12_gram212_run0 : Option (Grid 11) := box17503_12_gram212_run0Rows.map Grid.ofRows
private theorem box17503_12_gram212_run0_eq : (box17503_12_gram211_left.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a1438121a0a98064a797a184a174a140a1a041)) = box17503_12_gram212_run0 := by decide +kernel

private def box17503_12_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram212_run0.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a14381))).map Grid.toRows)
private def box17503_12_gram212_run8 : Option (Grid 11) := box17503_12_gram212_run8Rows.map Grid.ofRows
private theorem box17503_12_gram212_run8_eq : (box17503_12_gram212_run0.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a14381)) = box17503_12_gram212_run8 := by decide +kernel

private def box17503_12_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram212_run8.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a5))).map Grid.toRows)
private def box17503_12_gram212_run16 : Option (Grid 11) := box17503_12_gram212_run16Rows.map Grid.ofRows
private theorem box17503_12_gram212_run16_eq : (box17503_12_gram212_run8.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a5)) = box17503_12_gram212_run16 := by decide +kernel

private def box17503_12_gram212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram212_run16.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5))).map Grid.toRows)
private def box17503_12_gram212_run24 : Option (Grid 11) := box17503_12_gram212_run24Rows.map Grid.ofRows
private theorem box17503_12_gram212_run24_eq : (box17503_12_gram212_run16.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5)) = box17503_12_gram212_run24 := by decide +kernel

private def box17503_12_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram212_run24.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a27121807296))).map Grid.toRows)
private def box17503_12_gram212_run32 : Option (Grid 11) := box17503_12_gram212_run32Rows.map Grid.ofRows
private theorem box17503_12_gram212_run32_eq : (box17503_12_gram212_run24.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296927682a5a28592a172a1a27121807296)) = box17503_12_gram212_run32 := by decide +kernel

private def box17503_12_gram212_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram212_run32.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296))).map Grid.toRows)
private def box17503_12_gram212_run40 : Option (Grid 11) := box17503_12_gram212_run40Rows.map Grid.ofRows
private theorem box17503_12_gram212_run40_eq : (box17503_12_gram212_run32.bind (run row17503Orientation.signs 8 0x81323281823121808240321042984296)) = box17503_12_gram212_run40 := by decide +kernel

private theorem box17503_12_gram212_run : box17503_12_gram211_left.bind (run row17503Orientation.signs 48 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a1438121a0a98064a797a184a174a140a1a041) = box17503_12_gram212_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a1438121a0a98064a797a184a174a140a1a041 box17503_12_gram212_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a14381 box17503_12_gram212_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a5 box17503_12_gram212_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5 box17503_12_gram212_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x81323281823121808240321042984296927682a5a28592a172a1a27121807296 box17503_12_gram212_run32_eq (box17503_12_gram212_run40_eq)))))

def box17503_12_gram212 : Tree 11 := .close 48 0x81323281823121808240321042984296927682a5a28592a172a1a2712180729682a5a28592a172a1a27121a0729682a5a28592a172a1a27121a0a980729682a592a1a271a0414031729692a172a1438121a0a98064a797a184a174a140a1a041
private theorem box17503_12_gram212_checked : box17503_12_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram211_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram212_run (by decide +kernel)

private def box17503_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram211_right.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a864a791a4718387a184a174a140a1a081))).map Grid.toRows)
private def box17503_12_gram213_run0 : Option (Grid 11) := box17503_12_gram213_run0Rows.map Grid.ofRows
private theorem box17503_12_gram213_run0_eq : (box17503_12_gram211_right.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a864a791a4718387a184a174a140a1a081)) = box17503_12_gram213_run0 := by decide +kernel

private def box17503_12_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram213_run0.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a8))).map Grid.toRows)
private def box17503_12_gram213_run8 : Option (Grid 11) := box17503_12_gram213_run8Rows.map Grid.ofRows
private theorem box17503_12_gram213_run8_eq : (box17503_12_gram213_run0.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a8)) = box17503_12_gram213_run8 := by decide +kernel

private def box17503_12_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram213_run8.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a697))).map Grid.toRows)
private def box17503_12_gram213_run16 : Option (Grid 11) := box17503_12_gram213_run16Rows.map Grid.ofRows
private theorem box17503_12_gram213_run16_eq : (box17503_12_gram213_run8.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a697)) = box17503_12_gram213_run16 := by decide +kernel

private def box17503_12_gram213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram213_run16.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a9))).map Grid.toRows)
private def box17503_12_gram213_run24 : Option (Grid 11) := box17503_12_gram213_run24Rows.map Grid.ofRows
private theorem box17503_12_gram213_run24_eq : (box17503_12_gram213_run16.bind (run row17503Orientation.signs 8 0xa296a285824392a142a1a671a271726142a0218061a9)) = box17503_12_gram213_run24 := by decide +kernel

private def box17503_12_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram213_run24.bind (run row17503Orientation.signs 3 0xa296a2858243))).map Grid.toRows)
private def box17503_12_gram213_run32 : Option (Grid 11) := box17503_12_gram213_run32Rows.map Grid.ofRows
private theorem box17503_12_gram213_run32_eq : (box17503_12_gram213_run24.bind (run row17503Orientation.signs 3 0xa296a2858243)) = box17503_12_gram213_run32 := by decide +kernel

private theorem box17503_12_gram213_run : box17503_12_gram211_right.bind (run row17503Orientation.signs 35 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a864a791a4718387a184a174a140a1a081) = box17503_12_gram213_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a864a791a4718387a184a174a140a1a081 box17503_12_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a8 box17503_12_gram213_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a697 box17503_12_gram213_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa296a285824392a142a1a671a271726142a0218061a9 box17503_12_gram213_run24_eq (box17503_12_gram213_run32_eq))))

def box17503_12_gram213 : Tree 11 := .close 35 0xa296a285824392a142a1a671a271726142a0218061a982a5a671a271a0414031321061a9a6977296619497a192a14381a94121a091a864a791a4718387a184a174a140a1a081
private theorem box17503_12_gram213_checked : box17503_12_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram211_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram213_run (by decide +kernel)

def box17503_12_gram211 : Tree 11 := .split 16 0x9081a041403190a1438191a874837183908387a184a1a98193814381a0818031 1 10 (87961694398547) box17503_12_gram212 box17503_12_gram213
private theorem box17503_12_gram211_checked : box17503_12_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram211_run box17503_12_gram211_left_eq box17503_12_gram211_right_eq box17503_12_gram212_checked box17503_12_gram213_checked

def box17503_12_gram199 : Tree 11 := .split 1 0x91a8 1 8 (127412003606019) box17503_12_gram200 box17503_12_gram211
theorem box17503_12_gram199_checked : box17503_12_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram199_run box17503_12_gram199_left_eq box17503_12_gram199_right_eq box17503_12_gram200_checked box17503_12_gram211_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
