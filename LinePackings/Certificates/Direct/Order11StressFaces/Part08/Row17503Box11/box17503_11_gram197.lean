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
private def box17503_11_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram196_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_11_gram197_run0 : Option (Grid 11) := box17503_11_gram197_run0Rows.map Grid.ofRows
private theorem box17503_11_gram197_run0_eq : (box17503_11_gram196_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_11_gram197_run0 := by decide +kernel

private theorem box17503_11_gram197_run : box17503_11_gram196_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_11_gram197_run0 :=
  box17503_11_gram197_run0_eq

private def box17503_11_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram197_run0 0 0 1 8 (126722505192529) false).map Grid.toRows)
private def box17503_11_gram197_left : Option (Grid 11) := box17503_11_gram197_leftRows.map Grid.ofRows
private theorem box17503_11_gram197_left_eq : splitChild? row17503Orientation.signs box17503_11_gram197_run0 0 0 1 8 (126722505192529) false = box17503_11_gram197_left := by decide +kernel

private def box17503_11_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram197_run0 0 0 1 8 (126722505192529) true).map Grid.toRows)
private def box17503_11_gram197_right : Option (Grid 11) := box17503_11_gram197_rightRows.map Grid.ofRows
private theorem box17503_11_gram197_right_eq : splitChild? row17503Orientation.signs box17503_11_gram197_run0 0 0 1 8 (126722505192529) true = box17503_11_gram197_right := by decide +kernel

private def box17503_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram197_left.bind (run row17503Orientation.signs 8 0x9081a98090a17481a0419041a98484a1a08140818031))).map Grid.toRows)
private def box17503_11_gram198_run0 : Option (Grid 11) := box17503_11_gram198_run0Rows.map Grid.ofRows
private theorem box17503_11_gram198_run0_eq : (box17503_11_gram197_left.bind (run row17503Orientation.signs 8 0x9081a98090a17481a0419041a98484a1a08140818031)) = box17503_11_gram198_run0 := by decide +kernel

private def box17503_11_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram198_run0.bind (run row17503Orientation.signs 3 0x9081a98090a1))).map Grid.toRows)
private def box17503_11_gram198_run8 : Option (Grid 11) := box17503_11_gram198_run8Rows.map Grid.ofRows
private theorem box17503_11_gram198_run8_eq : (box17503_11_gram198_run0.bind (run row17503Orientation.signs 3 0x9081a98090a1)) = box17503_11_gram198_run8 := by decide +kernel

private theorem box17503_11_gram198_run : box17503_11_gram197_left.bind (run row17503Orientation.signs 11 0x9081a98090a17481a0419041a98484a1a08140818031) = box17503_11_gram198_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9081a98090a17481a0419041a98484a1a08140818031 box17503_11_gram198_run0_eq (box17503_11_gram198_run8_eq)

private def box17503_11_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram198_run8 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram198_left : Option (Grid 11) := box17503_11_gram198_leftRows.map Grid.ofRows
private theorem box17503_11_gram198_left_eq : splitChild? row17503Orientation.signs box17503_11_gram198_run8 0 0 1 10 (87089276379343) false = box17503_11_gram198_left := by decide +kernel

private def box17503_11_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram198_run8 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram198_right : Option (Grid 11) := box17503_11_gram198_rightRows.map Grid.ofRows
private theorem box17503_11_gram198_right_eq : splitChild? row17503Orientation.signs box17503_11_gram198_run8 0 0 1 10 (87089276379343) true = box17503_11_gram198_right := by decide +kernel

private def box17503_11_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram198_left.bind (run row17503Orientation.signs 2 0x97a1a041))).map Grid.toRows)
private def box17503_11_gram199_run0 : Option (Grid 11) := box17503_11_gram199_run0Rows.map Grid.ofRows
private theorem box17503_11_gram199_run0_eq : (box17503_11_gram198_left.bind (run row17503Orientation.signs 2 0x97a1a041)) = box17503_11_gram199_run0 := by decide +kernel

private theorem box17503_11_gram199_run : box17503_11_gram198_left.bind (run row17503Orientation.signs 2 0x97a1a041) = box17503_11_gram199_run0 :=
  box17503_11_gram199_run0_eq

private def box17503_11_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram199_run0 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram199_left : Option (Grid 11) := box17503_11_gram199_leftRows.map Grid.ofRows
private theorem box17503_11_gram199_left_eq : splitChild? row17503Orientation.signs box17503_11_gram199_run0 0 0 8 10 (-186899799350857) false = box17503_11_gram199_left := by decide +kernel

private def box17503_11_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram199_run0 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram199_right : Option (Grid 11) := box17503_11_gram199_rightRows.map Grid.ofRows
private theorem box17503_11_gram199_right_eq : splitChild? row17503Orientation.signs box17503_11_gram199_run0 0 0 8 10 (-186899799350857) true = box17503_11_gram199_right := by decide +kernel

private def box17503_11_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram199_left.bind (run row17503Orientation.signs 8 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0a98064a961a991a890a1a08184a0a980))).map Grid.toRows)
private def box17503_11_gram200_run0 : Option (Grid 11) := box17503_11_gram200_run0Rows.map Grid.ofRows
private theorem box17503_11_gram200_run0_eq : (box17503_11_gram199_left.bind (run row17503Orientation.signs 8 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0a98064a961a991a890a1a08184a0a980)) = box17503_11_gram200_run0 := by decide +kernel

private def box17503_11_gram200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram200_run0.bind (run row17503Orientation.signs 8 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0))).map Grid.toRows)
private def box17503_11_gram200_run8 : Option (Grid 11) := box17503_11_gram200_run8Rows.map Grid.ofRows
private theorem box17503_11_gram200_run8_eq : (box17503_11_gram200_run0.bind (run row17503Orientation.signs 8 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0)) = box17503_11_gram200_run8 := by decide +kernel

private def box17503_11_gram200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram200_run8.bind (run row17503Orientation.signs 8 0xa852a271726121808240421061a97296))).map Grid.toRows)
private def box17503_11_gram200_run16 : Option (Grid 11) := box17503_11_gram200_run16Rows.map Grid.ofRows
private theorem box17503_11_gram200_run16_eq : (box17503_11_gram200_run8.bind (run row17503Orientation.signs 8 0xa852a271726121808240421061a97296)) = box17503_11_gram200_run16 := by decide +kernel

private theorem box17503_11_gram200_run : box17503_11_gram199_left.bind (run row17503Orientation.signs 24 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0a98064a961a991a890a1a08184a0a980) = box17503_11_gram200_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0a98064a961a991a890a1a08184a0a980 box17503_11_gram200_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0 box17503_11_gram200_run8_eq (box17503_11_gram200_run16_eq))

def box17503_11_gram200 : Tree 11 := .close 24 0xa852a271726121808240421061a97296429692a1a671218064a9a697619421a0a98064a961a991a890a1a08184a0a980
private theorem box17503_11_gram200_checked : box17503_11_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram199_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram200_run (by decide +kernel)

private def box17503_11_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram199_right.bind (run row17503Orientation.signs 8 0x82a5a28554a164a951a8a980512050a882a5a081))).map Grid.toRows)
private def box17503_11_gram201_run0 : Option (Grid 11) := box17503_11_gram201_run0Rows.map Grid.ofRows
private theorem box17503_11_gram201_run0_eq : (box17503_11_gram199_right.bind (run row17503Orientation.signs 8 0x82a5a28554a164a951a8a980512050a882a5a081)) = box17503_11_gram201_run0 := by decide +kernel

private def box17503_11_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram201_run0.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
private def box17503_11_gram201_run8 : Option (Grid 11) := box17503_11_gram201_run8Rows.map Grid.ofRows
private theorem box17503_11_gram201_run8_eq : (box17503_11_gram201_run0.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_11_gram201_run8 := by decide +kernel

private theorem box17503_11_gram201_run : box17503_11_gram199_right.bind (run row17503Orientation.signs 10 0x82a5a28554a164a951a8a980512050a882a5a081) = box17503_11_gram201_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x82a5a28554a164a951a8a980512050a882a5a081 box17503_11_gram201_run0_eq (box17503_11_gram201_run8_eq)

private def box17503_11_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram201_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram201_left : Option (Grid 11) := box17503_11_gram201_leftRows.map Grid.ofRows
private theorem box17503_11_gram201_left_eq : splitChild? row17503Orientation.signs box17503_11_gram201_run8 0 0 1 8 (114613570270901) false = box17503_11_gram201_left := by decide +kernel

private def box17503_11_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram201_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram201_right : Option (Grid 11) := box17503_11_gram201_rightRows.map Grid.ofRows
private theorem box17503_11_gram201_right_eq : splitChild? row17503Orientation.signs box17503_11_gram201_run8 0 0 1 8 (114613570270901) true = box17503_11_gram201_right := by decide +kernel

private def box17503_11_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram201_left.bind (run row17503Orientation.signs 8 0xa271a28021808240842072964296927682a592a172a14281a0814081a251425180312180))).map Grid.toRows)
private def box17503_11_gram202_run0 : Option (Grid 11) := box17503_11_gram202_run0Rows.map Grid.ofRows
private theorem box17503_11_gram202_run0_eq : (box17503_11_gram201_left.bind (run row17503Orientation.signs 8 0xa271a28021808240842072964296927682a592a172a14281a0814081a251425180312180)) = box17503_11_gram202_run0 := by decide +kernel

private def box17503_11_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram202_run0.bind (run row17503Orientation.signs 8 0xa271a28021808240842072964296927682a592a1))).map Grid.toRows)
private def box17503_11_gram202_run8 : Option (Grid 11) := box17503_11_gram202_run8Rows.map Grid.ofRows
private theorem box17503_11_gram202_run8_eq : (box17503_11_gram202_run0.bind (run row17503Orientation.signs 8 0xa271a28021808240842072964296927682a592a1)) = box17503_11_gram202_run8 := by decide +kernel

private def box17503_11_gram202_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram202_run8.bind (run row17503Orientation.signs 2 0xa271a280))).map Grid.toRows)
private def box17503_11_gram202_run16 : Option (Grid 11) := box17503_11_gram202_run16Rows.map Grid.ofRows
private theorem box17503_11_gram202_run16_eq : (box17503_11_gram202_run8.bind (run row17503Orientation.signs 2 0xa271a280)) = box17503_11_gram202_run16 := by decide +kernel

private theorem box17503_11_gram202_run : box17503_11_gram201_left.bind (run row17503Orientation.signs 18 0xa271a28021808240842072964296927682a592a172a14281a0814081a251425180312180) = box17503_11_gram202_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0xa271a28021808240842072964296927682a592a172a14281a0814081a251425180312180 box17503_11_gram202_run0_eq (run_from_eq row17503Orientation.signs 8 2 0xa271a28021808240842072964296927682a592a1 box17503_11_gram202_run8_eq (box17503_11_gram202_run16_eq))

def box17503_11_gram202 : Tree 11 := .close 18 0xa271a28021808240842072964296927682a592a172a14281a0814081a251425180312180
private theorem box17503_11_gram202_checked : box17503_11_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram201_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram202_run (by decide +kernel)

private def box17503_11_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram201_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a2512180215051a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_11_gram203_run0 : Option (Grid 11) := box17503_11_gram203_run0Rows.map Grid.ofRows
private theorem box17503_11_gram203_run0_eq : (box17503_11_gram201_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a2512180215051a850a8718387a1a0818031)) = box17503_11_gram203_run0 := by decide +kernel

private def box17503_11_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram203_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251))).map Grid.toRows)
private def box17503_11_gram203_run8 : Option (Grid 11) := box17503_11_gram203_run8Rows.map Grid.ofRows
private theorem box17503_11_gram203_run8_eq : (box17503_11_gram203_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251)) = box17503_11_gram203_run8 := by decide +kernel

private theorem box17503_11_gram203_run : box17503_11_gram201_right.bind (run row17503Orientation.signs 16 0x21a921a77296927697a192a172a1a2512180215051a850a8718387a1a0818031) = box17503_11_gram203_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a921a77296927697a192a172a1a2512180215051a850a8718387a1a0818031 box17503_11_gram203_run0_eq (box17503_11_gram203_run8_eq)

def box17503_11_gram203 : Tree 11 := .close 16 0x21a921a77296927697a192a172a1a2512180215051a850a8718387a1a0818031
private theorem box17503_11_gram203_checked : box17503_11_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram201_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram203_run (by decide +kernel)

def box17503_11_gram201 : Tree 11 := .split 10 0x82a5a28554a164a951a8a980512050a882a5a081 1 8 (114613570270901) box17503_11_gram202 box17503_11_gram203
private theorem box17503_11_gram201_checked : box17503_11_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram199_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram201_run box17503_11_gram201_left_eq box17503_11_gram201_right_eq box17503_11_gram202_checked box17503_11_gram203_checked

def box17503_11_gram199 : Tree 11 := .split 2 0x97a1a041 8 10 (-186899799350857) box17503_11_gram200 box17503_11_gram201
private theorem box17503_11_gram199_checked : box17503_11_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram198_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram199_run box17503_11_gram199_left_eq box17503_11_gram199_right_eq box17503_11_gram200_checked box17503_11_gram201_checked

private def box17503_11_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram198_right.bind (run row17503Orientation.signs 8 0x64a9a98097a1908191a891a474a1a081))).map Grid.toRows)
private def box17503_11_gram204_run0 : Option (Grid 11) := box17503_11_gram204_run0Rows.map Grid.ofRows
private theorem box17503_11_gram204_run0_eq : (box17503_11_gram198_right.bind (run row17503Orientation.signs 8 0x64a9a98097a1908191a891a474a1a081)) = box17503_11_gram204_run0 := by decide +kernel

private theorem box17503_11_gram204_run : box17503_11_gram198_right.bind (run row17503Orientation.signs 8 0x64a9a98097a1908191a891a474a1a081) = box17503_11_gram204_run0 :=
  box17503_11_gram204_run0_eq

private def box17503_11_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram204_run0 0 0 8 10 (-186899799350857) false).map Grid.toRows)
private def box17503_11_gram204_left : Option (Grid 11) := box17503_11_gram204_leftRows.map Grid.ofRows
private theorem box17503_11_gram204_left_eq : splitChild? row17503Orientation.signs box17503_11_gram204_run0 0 0 8 10 (-186899799350857) false = box17503_11_gram204_left := by decide +kernel

private def box17503_11_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram204_run0 0 0 8 10 (-186899799350857) true).map Grid.toRows)
private def box17503_11_gram204_right : Option (Grid 11) := box17503_11_gram204_rightRows.map Grid.ofRows
private theorem box17503_11_gram204_right_eq : splitChild? row17503Orientation.signs box17503_11_gram204_run0 0 0 8 10 (-186899799350857) true = box17503_11_gram204_right := by decide +kernel

private def box17503_11_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram204_left.bind (run row17503Orientation.signs 8 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384718387a184a1a3814381a08184a0a980))).map Grid.toRows)
private def box17503_11_gram205_run0 : Option (Grid 11) := box17503_11_gram205_run0Rows.map Grid.ofRows
private theorem box17503_11_gram205_run0_eq : (box17503_11_gram204_left.bind (run row17503Orientation.signs 8 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384718387a184a1a3814381a08184a0a980)) = box17503_11_gram205_run0 := by decide +kernel

private def box17503_11_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram205_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384))).map Grid.toRows)
private def box17503_11_gram205_run8 : Option (Grid 11) := box17503_11_gram205_run8Rows.map Grid.ofRows
private theorem box17503_11_gram205_run8_eq : (box17503_11_gram205_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384)) = box17503_11_gram205_run8 := by decide +kernel

private def box17503_11_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram205_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a27172617251218072966194518397a174a192a142a0))).map Grid.toRows)
private def box17503_11_gram205_run16 : Option (Grid 11) := box17503_11_gram205_run16Rows.map Grid.ofRows
private theorem box17503_11_gram205_run16_eq : (box17503_11_gram205_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a27172617251218072966194518397a174a192a142a0)) = box17503_11_gram205_run16 := by decide +kernel

private def box17503_11_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram205_run16.bind (run row17503Orientation.signs 6 0x8420427682a5a27172617251))).map Grid.toRows)
private def box17503_11_gram205_run24 : Option (Grid 11) := box17503_11_gram205_run24Rows.map Grid.ofRows
private theorem box17503_11_gram205_run24_eq : (box17503_11_gram205_run16.bind (run row17503Orientation.signs 6 0x8420427682a5a27172617251)) = box17503_11_gram205_run24 := by decide +kernel

private theorem box17503_11_gram205_run : box17503_11_gram204_left.bind (run row17503Orientation.signs 30 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384718387a184a1a3814381a08184a0a980) = box17503_11_gram205_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384718387a184a1a3814381a08184a0a980 box17503_11_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384 box17503_11_gram205_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8420427682a5a27172617251218072966194518397a174a192a142a0 box17503_11_gram205_run16_eq (box17503_11_gram205_run24_eq)))

def box17503_11_gram205 : Tree 11 := .close 30 0x8420427682a5a27172617251218072966194518397a174a192a142a021a064a961a975a853a891a851a8a384718387a184a1a3814381a08184a0a980
private theorem box17503_11_gram205_checked : box17503_11_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram204_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram205_run (by decide +kernel)

private def box17503_11_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram204_right.bind (run row17503Orientation.signs 8 0x82a5a385a285518353a8a38575a853a8a381))).map Grid.toRows)
private def box17503_11_gram206_run0 : Option (Grid 11) := box17503_11_gram206_run0Rows.map Grid.ofRows
private theorem box17503_11_gram206_run0_eq : (box17503_11_gram204_right.bind (run row17503Orientation.signs 8 0x82a5a385a285518353a8a38575a853a8a381)) = box17503_11_gram206_run0 := by decide +kernel

private def box17503_11_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram206_run0.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
private def box17503_11_gram206_run8 : Option (Grid 11) := box17503_11_gram206_run8Rows.map Grid.ofRows
private theorem box17503_11_gram206_run8_eq : (box17503_11_gram206_run0.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_11_gram206_run8 := by decide +kernel

private theorem box17503_11_gram206_run : box17503_11_gram204_right.bind (run row17503Orientation.signs 9 0x82a5a385a285518353a8a38575a853a8a381) = box17503_11_gram206_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x82a5a385a285518353a8a38575a853a8a381 box17503_11_gram206_run0_eq (box17503_11_gram206_run8_eq)

private def box17503_11_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram206_run8 0 0 1 8 (114613570270901) false).map Grid.toRows)
private def box17503_11_gram206_left : Option (Grid 11) := box17503_11_gram206_leftRows.map Grid.ofRows
private theorem box17503_11_gram206_left_eq : splitChild? row17503Orientation.signs box17503_11_gram206_run8 0 0 1 8 (114613570270901) false = box17503_11_gram206_left := by decide +kernel

private def box17503_11_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram206_run8 0 0 1 8 (114613570270901) true).map Grid.toRows)
private def box17503_11_gram206_right : Option (Grid 11) := box17503_11_gram206_rightRows.map Grid.ofRows
private theorem box17503_11_gram206_right_eq : splitChild? row17503Orientation.signs box17503_11_gram206_run8 0 0 1 8 (114613570270901) true = box17503_11_gram206_right := by decide +kernel

private def box17503_11_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram206_left.bind (run row17503Orientation.signs 8 0x8420427682a5a28572a1a25121808240421051a87296429684a192a1408180312180))).map Grid.toRows)
private def box17503_11_gram207_run0 : Option (Grid 11) := box17503_11_gram207_run0Rows.map Grid.ofRows
private theorem box17503_11_gram207_run0_eq : (box17503_11_gram206_left.bind (run row17503Orientation.signs 8 0x8420427682a5a28572a1a25121808240421051a87296429684a192a1408180312180)) = box17503_11_gram207_run0 := by decide +kernel

private def box17503_11_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram207_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a28572a1a251218082404210))).map Grid.toRows)
private def box17503_11_gram207_run8 : Option (Grid 11) := box17503_11_gram207_run8Rows.map Grid.ofRows
private theorem box17503_11_gram207_run8_eq : (box17503_11_gram207_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a28572a1a251218082404210)) = box17503_11_gram207_run8 := by decide +kernel

private def box17503_11_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram207_run8.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_11_gram207_run16 : Option (Grid 11) := box17503_11_gram207_run16Rows.map Grid.ofRows
private theorem box17503_11_gram207_run16_eq : (box17503_11_gram207_run8.bind (run row17503Orientation.signs 1 0x8420)) = box17503_11_gram207_run16 := by decide +kernel

private theorem box17503_11_gram207_run : box17503_11_gram206_left.bind (run row17503Orientation.signs 17 0x8420427682a5a28572a1a25121808240421051a87296429684a192a1408180312180) = box17503_11_gram207_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8420427682a5a28572a1a25121808240421051a87296429684a192a1408180312180 box17503_11_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8420427682a5a28572a1a251218082404210 box17503_11_gram207_run8_eq (box17503_11_gram207_run16_eq))

def box17503_11_gram207 : Tree 11 := .close 17 0x8420427682a5a28572a1a25121808240421051a87296429684a192a1408180312180
private theorem box17503_11_gram207_checked : box17503_11_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram206_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram207_run (by decide +kernel)

private def box17503_11_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram206_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a851a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_11_gram208_run0 : Option (Grid 11) := box17503_11_gram208_run0Rows.map Grid.ofRows
private theorem box17503_11_gram208_run0_eq : (box17503_11_gram206_right.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a851a8718387a184a1a381a08190818031)) = box17503_11_gram208_run0 := by decide +kernel

private def box17503_11_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram208_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a8))).map Grid.toRows)
private def box17503_11_gram208_run8 : Option (Grid 11) := box17503_11_gram208_run8Rows.map Grid.ofRows
private theorem box17503_11_gram208_run8_eq : (box17503_11_gram208_run0.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a8)) = box17503_11_gram208_run8 := by decide +kernel

private def box17503_11_gram208_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram208_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a1))).map Grid.toRows)
private def box17503_11_gram208_run16 : Option (Grid 11) := box17503_11_gram208_run16Rows.map Grid.ofRows
private theorem box17503_11_gram208_run16_eq : (box17503_11_gram208_run8.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a1)) = box17503_11_gram208_run16 := by decide +kernel

private def box17503_11_gram208_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram208_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271))).map Grid.toRows)
private def box17503_11_gram208_run24 : Option (Grid 11) := box17503_11_gram208_run24Rows.map Grid.ofRows
private theorem box17503_11_gram208_run24_eq : (box17503_11_gram208_run16.bind (run row17503Orientation.signs 8 0x321021a932a821a77296927682a5a385a285824392a1a271)) = box17503_11_gram208_run24 := by decide +kernel

private def box17503_11_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram208_run24.bind (run row17503Orientation.signs 4 0x321021a932a821a7))).map Grid.toRows)
private def box17503_11_gram208_run32 : Option (Grid 11) := box17503_11_gram208_run32Rows.map Grid.ofRows
private theorem box17503_11_gram208_run32_eq : (box17503_11_gram208_run24.bind (run row17503Orientation.signs 4 0x321021a932a821a7)) = box17503_11_gram208_run32 := by decide +kernel

private theorem box17503_11_gram208_run : box17503_11_gram206_right.bind (run row17503Orientation.signs 36 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a851a8718387a184a1a381a08190818031) = box17503_11_gram208_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a851a8718387a184a1a381a08190818031 box17503_11_gram208_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a8 box17503_11_gram208_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a1 box17503_11_gram208_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a932a821a77296927682a5a385a285824392a1a271 box17503_11_gram208_run24_eq (box17503_11_gram208_run32_eq))))

def box17503_11_gram208 : Tree 11 := .close 36 0x321021a932a821a77296927682a5a385a285824392a1a271a25172512180321072964296518397a175a192a1438142a021a0a98053a891a851a8718387a184a1a381a08190818031
private theorem box17503_11_gram208_checked : box17503_11_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram206_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram208_run (by decide +kernel)

def box17503_11_gram206 : Tree 11 := .split 9 0x82a5a385a285518353a8a38575a853a8a381 1 8 (114613570270901) box17503_11_gram207 box17503_11_gram208
private theorem box17503_11_gram206_checked : box17503_11_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram204_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram206_run box17503_11_gram206_left_eq box17503_11_gram206_right_eq box17503_11_gram207_checked box17503_11_gram208_checked

def box17503_11_gram204 : Tree 11 := .split 8 0x64a9a98097a1908191a891a474a1a081 8 10 (-186899799350857) box17503_11_gram205 box17503_11_gram206
private theorem box17503_11_gram204_checked : box17503_11_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram198_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram204_run box17503_11_gram204_left_eq box17503_11_gram204_right_eq box17503_11_gram205_checked box17503_11_gram206_checked

def box17503_11_gram198 : Tree 11 := .split 11 0x9081a98090a17481a0419041a98484a1a08140818031 1 10 (87089276379343) box17503_11_gram199 box17503_11_gram204
private theorem box17503_11_gram198_checked : box17503_11_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram197_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram198_run box17503_11_gram198_left_eq box17503_11_gram198_right_eq box17503_11_gram199_checked box17503_11_gram204_checked

private def box17503_11_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram197_right.bind (run row17503Orientation.signs 8 0x64a9a9809081a041403190a14381a94191a8908384a19381a0818031))).map Grid.toRows)
private def box17503_11_gram209_run0 : Option (Grid 11) := box17503_11_gram209_run0Rows.map Grid.ofRows
private theorem box17503_11_gram209_run0_eq : (box17503_11_gram197_right.bind (run row17503Orientation.signs 8 0x64a9a9809081a041403190a14381a94191a8908384a19381a0818031)) = box17503_11_gram209_run0 := by decide +kernel

private def box17503_11_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram209_run0.bind (run row17503Orientation.signs 6 0x64a9a9809081a041403190a1))).map Grid.toRows)
private def box17503_11_gram209_run8 : Option (Grid 11) := box17503_11_gram209_run8Rows.map Grid.ofRows
private theorem box17503_11_gram209_run8_eq : (box17503_11_gram209_run0.bind (run row17503Orientation.signs 6 0x64a9a9809081a041403190a1)) = box17503_11_gram209_run8 := by decide +kernel

private theorem box17503_11_gram209_run : box17503_11_gram197_right.bind (run row17503Orientation.signs 14 0x64a9a9809081a041403190a14381a94191a8908384a19381a0818031) = box17503_11_gram209_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x64a9a9809081a041403190a14381a94191a8908384a19381a0818031 box17503_11_gram209_run0_eq (box17503_11_gram209_run8_eq)

private def box17503_11_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram209_run8 0 0 1 10 (87089276379343) false).map Grid.toRows)
private def box17503_11_gram209_left : Option (Grid 11) := box17503_11_gram209_leftRows.map Grid.ofRows
private theorem box17503_11_gram209_left_eq : splitChild? row17503Orientation.signs box17503_11_gram209_run8 0 0 1 10 (87089276379343) false = box17503_11_gram209_left := by decide +kernel

private def box17503_11_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram209_run8 0 0 1 10 (87089276379343) true).map Grid.toRows)
private def box17503_11_gram209_right : Option (Grid 11) := box17503_11_gram209_rightRows.map Grid.ofRows
private theorem box17503_11_gram209_right_eq : splitChild? row17503Orientation.signs box17503_11_gram209_run8 0 0 1 10 (87089276379343) true = box17503_11_gram209_right := by decide +kernel

private def box17503_11_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram209_left.bind (run row17503Orientation.signs 8 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0a980a041403197a14381718387a184a1))).map Grid.toRows)
private def box17503_11_gram210_run0 : Option (Grid 11) := box17503_11_gram210_run0Rows.map Grid.ofRows
private theorem box17503_11_gram210_run0_eq : (box17503_11_gram209_left.bind (run row17503Orientation.signs 8 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0a980a041403197a14381718387a184a1)) = box17503_11_gram210_run0 := by decide +kernel

private def box17503_11_gram210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram210_run0.bind (run row17503Orientation.signs 8 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0))).map Grid.toRows)
private def box17503_11_gram210_run8 : Option (Grid 11) := box17503_11_gram210_run8Rows.map Grid.ofRows
private theorem box17503_11_gram210_run8_eq : (box17503_11_gram210_run0.bind (run row17503Orientation.signs 8 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0)) = box17503_11_gram210_run8 := by decide +kernel

private def box17503_11_gram210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram210_run8.bind (run row17503Orientation.signs 8 0xa852a27182313210729682a592a1a2712180))).map Grid.toRows)
private def box17503_11_gram210_run16 : Option (Grid 11) := box17503_11_gram210_run16Rows.map Grid.ofRows
private theorem box17503_11_gram210_run16_eq : (box17503_11_gram210_run8.bind (run row17503Orientation.signs 8 0xa852a27182313210729682a592a1a2712180)) = box17503_11_gram210_run16 := by decide +kernel

private def box17503_11_gram210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram210_run16.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_11_gram210_run24 : Option (Grid 11) := box17503_11_gram210_run24Rows.map Grid.ofRows
private theorem box17503_11_gram210_run24_eq : (box17503_11_gram210_run16.bind (run row17503Orientation.signs 1 0xa852)) = box17503_11_gram210_run24 := by decide +kernel

private theorem box17503_11_gram210_run : box17503_11_gram209_left.bind (run row17503Orientation.signs 25 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0a980a041403197a14381718387a184a1) = box17503_11_gram210_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0a980a041403197a14381718387a184a1 box17503_11_gram210_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0 box17503_11_gram210_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a27182313210729682a592a1a2712180 box17503_11_gram210_run16_eq (box17503_11_gram210_run24_eq)))

def box17503_11_gram210 : Tree 11 := .close 25 0xa852a27182313210729682a592a1a271218082a5a271729692a1a271729692a121a0a980a041403197a14381718387a184a1
private theorem box17503_11_gram210_checked : box17503_11_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram209_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram210_run (by decide +kernel)

private def box17503_11_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram209_right.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a891a4718387a1a081))).map Grid.toRows)
private def box17503_11_gram211_run0 : Option (Grid 11) := box17503_11_gram211_run0Rows.map Grid.ofRows
private theorem box17503_11_gram211_run0_eq : (box17503_11_gram209_right.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a891a4718387a1a081)) = box17503_11_gram211_run0 := by decide +kernel

private def box17503_11_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram211_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a1))).map Grid.toRows)
private def box17503_11_gram211_run8 : Option (Grid 11) := box17503_11_gram211_run8Rows.map Grid.ofRows
private theorem box17503_11_gram211_run8_eq : (box17503_11_gram211_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a1)) = box17503_11_gram211_run8 := by decide +kernel

private def box17503_11_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram211_run8.bind (run row17503Orientation.signs 6 0xa852a27182717261218061a9))).map Grid.toRows)
private def box17503_11_gram211_run16 : Option (Grid 11) := box17503_11_gram211_run16Rows.map Grid.ofRows
private theorem box17503_11_gram211_run16_eq : (box17503_11_gram211_run8.bind (run row17503Orientation.signs 6 0xa852a27182717261218061a9)) = box17503_11_gram211_run16 := by decide +kernel

private theorem box17503_11_gram211_run : box17503_11_gram209_right.bind (run row17503Orientation.signs 22 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a891a4718387a1a081) = box17503_11_gram211_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a891a4718387a1a081 box17503_11_gram211_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a1 box17503_11_gram211_run8_eq (box17503_11_gram211_run16_eq))

def box17503_11_gram211 : Tree 11 := .close 22 0xa852a27182717261218061a982a5a671a27161a9a6977296619497a192a1a94121a091a891a4718387a1a081
private theorem box17503_11_gram211_checked : box17503_11_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram209_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram211_run (by decide +kernel)

def box17503_11_gram209 : Tree 11 := .split 14 0x64a9a9809081a041403190a14381a94191a8908384a19381a0818031 1 10 (87089276379343) box17503_11_gram210 box17503_11_gram211
private theorem box17503_11_gram209_checked : box17503_11_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram197_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram209_run box17503_11_gram209_left_eq box17503_11_gram209_right_eq box17503_11_gram210_checked box17503_11_gram211_checked

def box17503_11_gram197 : Tree 11 := .split 1 0x91a8 1 8 (126722505192529) box17503_11_gram198 box17503_11_gram209
theorem box17503_11_gram197_checked : box17503_11_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram196_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram197_run box17503_11_gram197_left_eq box17503_11_gram197_right_eq box17503_11_gram198_checked box17503_11_gram209_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
