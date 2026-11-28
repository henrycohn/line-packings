module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram200_left.bind (run row17503Orientation.signs 2 0x95a891a8))).map Grid.toRows)
private def box17503_13_gram201_run0 : Option (Grid 11) := box17503_13_gram201_run0Rows.map Grid.ofRows
private theorem box17503_13_gram201_run0_eq : (box17503_13_gram200_left.bind (run row17503Orientation.signs 2 0x95a891a8)) = box17503_13_gram201_run0 := by decide +kernel

private theorem box17503_13_gram201_run : box17503_13_gram200_left.bind (run row17503Orientation.signs 2 0x95a891a8) = box17503_13_gram201_run0 :=
  box17503_13_gram201_run0_eq

private def box17503_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram201_run0 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram201_left : Option (Grid 11) := box17503_13_gram201_leftRows.map Grid.ofRows
private theorem box17503_13_gram201_left_eq : splitChild? row17503Orientation.signs box17503_13_gram201_run0 0 0 1 8 (128102879811978) false = box17503_13_gram201_left := by decide +kernel

private def box17503_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram201_run0 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram201_right : Option (Grid 11) := box17503_13_gram201_rightRows.map Grid.ofRows
private theorem box17503_13_gram201_right_eq : splitChild? row17503Orientation.signs box17503_13_gram201_run0 0 0 1 8 (128102879811978) true = box17503_13_gram201_right := by decide +kernel

private def box17503_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram201_left.bind (run row17503Orientation.signs 8 0x908190a17481a041904184a1a981a08140818031))).map Grid.toRows)
private def box17503_13_gram202_run0 : Option (Grid 11) := box17503_13_gram202_run0Rows.map Grid.ofRows
private theorem box17503_13_gram202_run0_eq : (box17503_13_gram201_left.bind (run row17503Orientation.signs 8 0x908190a17481a041904184a1a981a08140818031)) = box17503_13_gram202_run0 := by decide +kernel

private def box17503_13_gram202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram202_run0.bind (run row17503Orientation.signs 2 0x908190a1))).map Grid.toRows)
private def box17503_13_gram202_run8 : Option (Grid 11) := box17503_13_gram202_run8Rows.map Grid.ofRows
private theorem box17503_13_gram202_run8_eq : (box17503_13_gram202_run0.bind (run row17503Orientation.signs 2 0x908190a1)) = box17503_13_gram202_run8 := by decide +kernel

private theorem box17503_13_gram202_run : box17503_13_gram201_left.bind (run row17503Orientation.signs 10 0x908190a17481a041904184a1a981a08140818031) = box17503_13_gram202_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x908190a17481a041904184a1a981a08140818031 box17503_13_gram202_run0_eq (box17503_13_gram202_run8_eq)

private def box17503_13_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram202_run8 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram202_left : Option (Grid 11) := box17503_13_gram202_leftRows.map Grid.ofRows
private theorem box17503_13_gram202_left_eq : splitChild? row17503Orientation.signs box17503_13_gram202_run8 0 0 1 10 (88835589508000) false = box17503_13_gram202_left := by decide +kernel

private def box17503_13_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram202_run8 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram202_right : Option (Grid 11) := box17503_13_gram202_rightRows.map Grid.ofRows
private theorem box17503_13_gram202_right_eq : splitChild? row17503Orientation.signs box17503_13_gram202_run8 0 0 1 10 (88835589508000) true = box17503_13_gram202_right := by decide +kernel

private def box17503_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram202_left.bind (run row17503Orientation.signs 2 0x97a1a041))).map Grid.toRows)
private def box17503_13_gram203_run0 : Option (Grid 11) := box17503_13_gram203_run0Rows.map Grid.ofRows
private theorem box17503_13_gram203_run0_eq : (box17503_13_gram202_left.bind (run row17503Orientation.signs 2 0x97a1a041)) = box17503_13_gram203_run0 := by decide +kernel

private theorem box17503_13_gram203_run : box17503_13_gram202_left.bind (run row17503Orientation.signs 2 0x97a1a041) = box17503_13_gram203_run0 :=
  box17503_13_gram203_run0_eq

private def box17503_13_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram203_run0 0 0 8 10 (-187858038704700) false).map Grid.toRows)
private def box17503_13_gram203_left : Option (Grid 11) := box17503_13_gram203_leftRows.map Grid.ofRows
private theorem box17503_13_gram203_left_eq : splitChild? row17503Orientation.signs box17503_13_gram203_run0 0 0 8 10 (-187858038704700) false = box17503_13_gram203_left := by decide +kernel

private def box17503_13_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram203_run0 0 0 8 10 (-187858038704700) true).map Grid.toRows)
private def box17503_13_gram203_right : Option (Grid 11) := box17503_13_gram203_rightRows.map Grid.ofRows
private theorem box17503_13_gram203_right_eq : splitChild? row17503Orientation.signs box17503_13_gram203_run0 0 0 8 10 (-187858038704700) true = box17503_13_gram203_right := by decide +kernel

private def box17503_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram203_left.bind (run row17503Orientation.signs 8 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a99184718397a187a184a190a1a081a980))).map Grid.toRows)
private def box17503_13_gram204_run0 : Option (Grid 11) := box17503_13_gram204_run0Rows.map Grid.ofRows
private theorem box17503_13_gram204_run0_eq : (box17503_13_gram203_left.bind (run row17503Orientation.signs 8 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a99184718397a187a184a190a1a081a980)) = box17503_13_gram204_run0 := by decide +kernel

private def box17503_13_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram204_run0.bind (run row17503Orientation.signs 8 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a9))).map Grid.toRows)
private def box17503_13_gram204_run8 : Option (Grid 11) := box17503_13_gram204_run8Rows.map Grid.ofRows
private theorem box17503_13_gram204_run8_eq : (box17503_13_gram204_run0.bind (run row17503Orientation.signs 8 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a9)) = box17503_13_gram204_run8 := by decide +kernel

private def box17503_13_gram204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram204_run8.bind (run row17503Orientation.signs 8 0xa852a27172612180824061a97296429692a172a1a6712180))).map Grid.toRows)
private def box17503_13_gram204_run16 : Option (Grid 11) := box17503_13_gram204_run16Rows.map Grid.ofRows
private theorem box17503_13_gram204_run16_eq : (box17503_13_gram204_run8.bind (run row17503Orientation.signs 8 0xa852a27172612180824061a97296429692a172a1a6712180)) = box17503_13_gram204_run16 := by decide +kernel

private def box17503_13_gram204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram204_run16.bind (run row17503Orientation.signs 4 0xa852a27172612180))).map Grid.toRows)
private def box17503_13_gram204_run24 : Option (Grid 11) := box17503_13_gram204_run24Rows.map Grid.ofRows
private theorem box17503_13_gram204_run24_eq : (box17503_13_gram204_run16.bind (run row17503Orientation.signs 4 0xa852a27172612180)) = box17503_13_gram204_run24 := by decide +kernel

private theorem box17503_13_gram204_run : box17503_13_gram203_left.bind (run row17503Orientation.signs 28 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a99184718397a187a184a190a1a081a980) = box17503_13_gram204_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a99184718397a187a184a190a1a081a980 box17503_13_gram204_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a9 box17503_13_gram204_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa852a27172612180824061a97296429692a172a1a6712180 box17503_13_gram204_run16_eq (box17503_13_gram204_run24_eq)))

def box17503_13_gram204 : Tree 11 := .close 28 0xa852a27172612180824061a97296429692a172a1a671218084a964a961a9a697619421a0a98064a99184718397a187a184a190a1a081a980
private theorem box17503_13_gram204_checked : box17503_13_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram203_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram204_run (by decide +kernel)

private def box17503_13_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram203_right.bind (run row17503Orientation.signs 6 0x518364a953a8a980a310a081))).map Grid.toRows)
private def box17503_13_gram205_run0 : Option (Grid 11) := box17503_13_gram205_run0Rows.map Grid.ofRows
private theorem box17503_13_gram205_run0_eq : (box17503_13_gram203_right.bind (run row17503Orientation.signs 6 0x518364a953a8a980a310a081)) = box17503_13_gram205_run0 := by decide +kernel

private theorem box17503_13_gram205_run : box17503_13_gram203_right.bind (run row17503Orientation.signs 6 0x518364a953a8a980a310a081) = box17503_13_gram205_run0 :=
  box17503_13_gram205_run0_eq

private def box17503_13_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram205_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram205_left : Option (Grid 11) := box17503_13_gram205_leftRows.map Grid.ofRows
private theorem box17503_13_gram205_left_eq : splitChild? row17503Orientation.signs box17503_13_gram205_run0 0 0 1 8 (116080718971593) false = box17503_13_gram205_left := by decide +kernel

private def box17503_13_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram205_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram205_right : Option (Grid 11) := box17503_13_gram205_rightRows.map Grid.ofRows
private theorem box17503_13_gram205_right_eq : splitChild? row17503Orientation.signs box17503_13_gram205_run0 0 0 1 8 (116080718971593) true = box17503_13_gram205_right := by decide +kernel

private def box17503_13_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram205_left.bind (run row17503Orientation.signs 8 0x21a77296a285976292a182a172a1a25121808240421051a8429684a192a1408180312180))).map Grid.toRows)
private def box17503_13_gram206_run0 : Option (Grid 11) := box17503_13_gram206_run0Rows.map Grid.ofRows
private theorem box17503_13_gram206_run0_eq : (box17503_13_gram205_left.bind (run row17503Orientation.signs 8 0x21a77296a285976292a182a172a1a25121808240421051a8429684a192a1408180312180)) = box17503_13_gram206_run0 := by decide +kernel

private def box17503_13_gram206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram206_run0.bind (run row17503Orientation.signs 8 0x21a77296a285976292a182a172a1a25121808240))).map Grid.toRows)
private def box17503_13_gram206_run8 : Option (Grid 11) := box17503_13_gram206_run8Rows.map Grid.ofRows
private theorem box17503_13_gram206_run8_eq : (box17503_13_gram206_run0.bind (run row17503Orientation.signs 8 0x21a77296a285976292a182a172a1a25121808240)) = box17503_13_gram206_run8 := by decide +kernel

private def box17503_13_gram206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram206_run8.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_13_gram206_run16 : Option (Grid 11) := box17503_13_gram206_run16Rows.map Grid.ofRows
private theorem box17503_13_gram206_run16_eq : (box17503_13_gram206_run8.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_13_gram206_run16 := by decide +kernel

private theorem box17503_13_gram206_run : box17503_13_gram205_left.bind (run row17503Orientation.signs 18 0x21a77296a285976292a182a172a1a25121808240421051a8429684a192a1408180312180) = box17503_13_gram206_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a77296a285976292a182a172a1a25121808240421051a8429684a192a1408180312180 box17503_13_gram206_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a285976292a182a172a1a25121808240 box17503_13_gram206_run8_eq (box17503_13_gram206_run16_eq))

def box17503_13_gram206 : Tree 11 := .close 18 0x21a77296a285976292a182a172a1a25121808240421051a8429684a192a1408180312180
private theorem box17503_13_gram206_checked : box17503_13_gram206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram205_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram206_run (by decide +kernel)

private def box17503_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram205_right.bind (run row17503Orientation.signs 8 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0a98091a851a8718387a1a08190818031))).map Grid.toRows)
private def box17503_13_gram207_run0 : Option (Grid 11) := box17503_13_gram207_run0Rows.map Grid.ofRows
private theorem box17503_13_gram207_run0_eq : (box17503_13_gram205_right.bind (run row17503Orientation.signs 8 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0a98091a851a8718387a1a08190818031)) = box17503_13_gram207_run0 := by decide +kernel

private def box17503_13_gram207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram207_run0.bind (run row17503Orientation.signs 8 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0))).map Grid.toRows)
private def box17503_13_gram207_run8 : Option (Grid 11) := box17503_13_gram207_run8Rows.map Grid.ofRows
private theorem box17503_13_gram207_run8_eq : (box17503_13_gram207_run0.bind (run row17503Orientation.signs 8 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0)) = box17503_13_gram207_run8 := by decide +kernel

private def box17503_13_gram207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram207_run8.bind (run row17503Orientation.signs 8 0xa152a291a27121808240842072964296927682a5))).map Grid.toRows)
private def box17503_13_gram207_run16 : Option (Grid 11) := box17503_13_gram207_run16Rows.map Grid.ofRows
private theorem box17503_13_gram207_run16_eq : (box17503_13_gram207_run8.bind (run row17503Orientation.signs 8 0xa152a291a27121808240842072964296927682a5)) = box17503_13_gram207_run16 := by decide +kernel

private def box17503_13_gram207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram207_run16.bind (run row17503Orientation.signs 2 0xa152a291))).map Grid.toRows)
private def box17503_13_gram207_run24 : Option (Grid 11) := box17503_13_gram207_run24Rows.map Grid.ofRows
private theorem box17503_13_gram207_run24_eq : (box17503_13_gram207_run16.bind (run row17503Orientation.signs 2 0xa152a291)) = box17503_13_gram207_run24 := by decide +kernel

private theorem box17503_13_gram207_run : box17503_13_gram205_right.bind (run row17503Orientation.signs 26 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0a98091a851a8718387a1a08190818031) = box17503_13_gram207_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0a98091a851a8718387a1a08190818031 box17503_13_gram207_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0 box17503_13_gram207_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa152a291a27121808240842072964296927682a5 box17503_13_gram207_run16_eq (box17503_13_gram207_run24_eq)))

def box17503_13_gram207 : Tree 11 := .close 26 0xa152a291a27121808240842072964296927682a597a192a172a142a14081a25142a021a0a98091a851a8718387a1a08190818031
private theorem box17503_13_gram207_checked : box17503_13_gram207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram205_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram207_run (by decide +kernel)

def box17503_13_gram205 : Tree 11 := .split 6 0x518364a953a8a980a310a081 1 8 (116080718971593) box17503_13_gram206 box17503_13_gram207
private theorem box17503_13_gram205_checked : box17503_13_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram203_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram205_run box17503_13_gram205_left_eq box17503_13_gram205_right_eq box17503_13_gram206_checked box17503_13_gram207_checked

def box17503_13_gram203 : Tree 11 := .split 2 0x97a1a041 8 10 (-187858038704700) box17503_13_gram204 box17503_13_gram205
private theorem box17503_13_gram203_checked : box17503_13_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram202_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram203_run box17503_13_gram203_left_eq box17503_13_gram203_right_eq box17503_13_gram204_checked box17503_13_gram205_checked

private def box17503_13_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram202_right.bind (run row17503Orientation.signs 8 0x619464a9a98097a174a1908191a4718387a1a081))).map Grid.toRows)
private def box17503_13_gram208_run0 : Option (Grid 11) := box17503_13_gram208_run0Rows.map Grid.ofRows
private theorem box17503_13_gram208_run0_eq : (box17503_13_gram202_right.bind (run row17503Orientation.signs 8 0x619464a9a98097a174a1908191a4718387a1a081)) = box17503_13_gram208_run0 := by decide +kernel

private def box17503_13_gram208_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram208_run0.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_13_gram208_run8 : Option (Grid 11) := box17503_13_gram208_run8Rows.map Grid.ofRows
private theorem box17503_13_gram208_run8_eq : (box17503_13_gram208_run0.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_13_gram208_run8 := by decide +kernel

private theorem box17503_13_gram208_run : box17503_13_gram202_right.bind (run row17503Orientation.signs 10 0x619464a9a98097a174a1908191a4718387a1a081) = box17503_13_gram208_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x619464a9a98097a174a1908191a4718387a1a081 box17503_13_gram208_run0_eq (box17503_13_gram208_run8_eq)

private def box17503_13_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram208_run8 0 0 8 10 (-187858038704700) false).map Grid.toRows)
private def box17503_13_gram208_left : Option (Grid 11) := box17503_13_gram208_leftRows.map Grid.ofRows
private theorem box17503_13_gram208_left_eq : splitChild? row17503Orientation.signs box17503_13_gram208_run8 0 0 8 10 (-187858038704700) false = box17503_13_gram208_left := by decide +kernel

private def box17503_13_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram208_run8 0 0 8 10 (-187858038704700) true).map Grid.toRows)
private def box17503_13_gram208_right : Option (Grid 11) := box17503_13_gram208_rightRows.map Grid.ofRows
private theorem box17503_13_gram208_right_eq : splitChild? row17503Orientation.signs box17503_13_gram208_run8 0 0 8 10 (-187858038704700) true = box17503_13_gram208_right := by decide +kernel

private def box17503_13_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram208_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a89184a084718387a184a190a1a081a980))).map Grid.toRows)
private def box17503_13_gram209_run0 : Option (Grid 11) := box17503_13_gram209_run0Rows.map Grid.ofRows
private theorem box17503_13_gram209_run0_eq : (box17503_13_gram208_left.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a89184a084718387a184a190a1a081a980)) = box17503_13_gram209_run0 := by decide +kernel

private def box17503_13_gram209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram209_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a8))).map Grid.toRows)
private def box17503_13_gram209_run8 : Option (Grid 11) := box17503_13_gram209_run8Rows.map Grid.ofRows
private theorem box17503_13_gram209_run8_eq : (box17503_13_gram209_run0.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a8)) = box17503_13_gram209_run8 := by decide +kernel

private def box17503_13_gram209_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram209_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285718392a1a27172612180824087a9729642966194))).map Grid.toRows)
private def box17503_13_gram209_run16 : Option (Grid 11) := box17503_13_gram209_run16Rows.map Grid.ofRows
private theorem box17503_13_gram209_run16_eq : (box17503_13_gram209_run8.bind (run row17503Orientation.signs 8 0x21a72187729682a5a285718392a1a27172612180824087a9729642966194)) = box17503_13_gram209_run16 := by decide +kernel

private def box17503_13_gram209_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram209_run16.bind (run row17503Orientation.signs 7 0x21a72187729682a5a285718392a1))).map Grid.toRows)
private def box17503_13_gram209_run24 : Option (Grid 11) := box17503_13_gram209_run24Rows.map Grid.ofRows
private theorem box17503_13_gram209_run24_eq : (box17503_13_gram209_run16.bind (run row17503Orientation.signs 7 0x21a72187729682a5a285718392a1)) = box17503_13_gram209_run24 := by decide +kernel

private theorem box17503_13_gram209_run : box17503_13_gram208_left.bind (run row17503Orientation.signs 31 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a89184a084718387a184a190a1a081a980) = box17503_13_gram209_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a89184a084718387a184a190a1a081a980 box17503_13_gram209_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a8 box17503_13_gram209_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a72187729682a5a285718392a1a27172612180824087a9729642966194 box17503_13_gram209_run16_eq (box17503_13_gram209_run24_eq)))

def box17503_13_gram209 : Tree 11 := .close 31 0x21a72187729682a5a285718392a1a27172612180824087a972964296619497a192a042a021a0a98064a961a990a89184a084718387a184a190a1a081a980
private theorem box17503_13_gram209_checked : box17503_13_gram209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram208_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram209_run (by decide +kernel)

private def box17503_13_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram208_right.bind (run row17503Orientation.signs 8 0x53a882a5a38542a075a853a8a285a381))).map Grid.toRows)
private def box17503_13_gram210_run0 : Option (Grid 11) := box17503_13_gram210_run0Rows.map Grid.ofRows
private theorem box17503_13_gram210_run0_eq : (box17503_13_gram208_right.bind (run row17503Orientation.signs 8 0x53a882a5a38542a075a853a8a285a381)) = box17503_13_gram210_run0 := by decide +kernel

private theorem box17503_13_gram210_run : box17503_13_gram208_right.bind (run row17503Orientation.signs 8 0x53a882a5a38542a075a853a8a285a381) = box17503_13_gram210_run0 :=
  box17503_13_gram210_run0_eq

private def box17503_13_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram210_run0 0 0 1 8 (116080718971593) false).map Grid.toRows)
private def box17503_13_gram210_left : Option (Grid 11) := box17503_13_gram210_leftRows.map Grid.ofRows
private theorem box17503_13_gram210_left_eq : splitChild? row17503Orientation.signs box17503_13_gram210_run0 0 0 1 8 (116080718971593) false = box17503_13_gram210_left := by decide +kernel

private def box17503_13_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram210_run0 0 0 1 8 (116080718971593) true).map Grid.toRows)
private def box17503_13_gram210_right : Option (Grid 11) := box17503_13_gram210_rightRows.map Grid.ofRows
private theorem box17503_13_gram210_right_eq : splitChild? row17503Orientation.signs box17503_13_gram210_run0 0 0 1 8 (116080718971593) true = box17503_13_gram210_right := by decide +kernel

private def box17503_13_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram210_left.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a872964296518384a192a1978142819081408180312180))).map Grid.toRows)
private def box17503_13_gram211_run0 : Option (Grid 11) := box17503_13_gram211_run0Rows.map Grid.ofRows
private theorem box17503_13_gram211_run0_eq : (box17503_13_gram210_left.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a872964296518384a192a1978142819081408180312180)) = box17503_13_gram211_run0 := by decide +kernel

private def box17503_13_gram211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram211_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a8729642965183))).map Grid.toRows)
private def box17503_13_gram211_run8 : Option (Grid 11) := box17503_13_gram211_run8Rows.map Grid.ofRows
private theorem box17503_13_gram211_run8_eq : (box17503_13_gram211_run0.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a8729642965183)) = box17503_13_gram211_run8 := by decide +kernel

private def box17503_13_gram211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram211_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a572a5a28575a192a1))).map Grid.toRows)
private def box17503_13_gram211_run16 : Option (Grid 11) := box17503_13_gram211_run16Rows.map Grid.ofRows
private theorem box17503_13_gram211_run16_eq : (box17503_13_gram211_run8.bind (run row17503Orientation.signs 8 0x8642867187214280218082407296427682a572a5a28575a192a1)) = box17503_13_gram211_run16 := by decide +kernel

private def box17503_13_gram211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram211_run16.bind (run row17503Orientation.signs 5 0x86428671872142802180))).map Grid.toRows)
private def box17503_13_gram211_run24 : Option (Grid 11) := box17503_13_gram211_run24Rows.map Grid.ofRows
private theorem box17503_13_gram211_run24_eq : (box17503_13_gram211_run16.bind (run row17503Orientation.signs 5 0x86428671872142802180)) = box17503_13_gram211_run24 := by decide +kernel

private theorem box17503_13_gram211_run : box17503_13_gram210_left.bind (run row17503Orientation.signs 29 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a872964296518384a192a1978142819081408180312180) = box17503_13_gram211_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a872964296518384a192a1978142819081408180312180 box17503_13_gram211_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a8729642965183 box17503_13_gram211_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8642867187214280218082407296427682a572a5a28575a192a1 box17503_13_gram211_run16_eq (box17503_13_gram211_run24_eq)))

def box17503_13_gram211 : Tree 11 := .close 29 0x8642867187214280218082407296427682a572a5a28575a192a1a251a9802180824051a872964296518384a192a1978142819081408180312180
private theorem box17503_13_gram211_checked : box17503_13_gram211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram210_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram211_run (by decide +kernel)

private def box17503_13_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram210_right.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a98053a851a8718387a1a381a08190818031))).map Grid.toRows)
private def box17503_13_gram212_run0 : Option (Grid 11) := box17503_13_gram212_run0Rows.map Grid.ofRows
private theorem box17503_13_gram212_run0_eq : (box17503_13_gram210_right.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a98053a851a8718387a1a381a08190818031)) = box17503_13_gram212_run0 := by decide +kernel

private def box17503_13_gram212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram212_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a980))).map Grid.toRows)
private def box17503_13_gram212_run8 : Option (Grid 11) := box17503_13_gram212_run8Rows.map Grid.ofRows
private theorem box17503_13_gram212_run8_eq : (box17503_13_gram212_run0.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a980)) = box17503_13_gram212_run8 := by decide +kernel

private def box17503_13_gram212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram212_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251218064a97296))).map Grid.toRows)
private def box17503_13_gram212_run16 : Option (Grid 11) := box17503_13_gram212_run16Rows.map Grid.ofRows
private theorem box17503_13_gram212_run16_eq : (box17503_13_gram212_run8.bind (run row17503Orientation.signs 8 0x8420427682a5a2717251218064a97296)) = box17503_13_gram212_run16 := by decide +kernel

private theorem box17503_13_gram212_run : box17503_13_gram210_right.bind (run row17503Orientation.signs 24 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a98053a851a8718387a1a381a08190818031) = box17503_13_gram212_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a98053a851a8718387a1a381a08190818031 box17503_13_gram212_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a980 box17503_13_gram212_run8_eq (box17503_13_gram212_run16_eq))

def box17503_13_gram212 : Tree 11 := .close 24 0x8420427682a5a2717251218064a97296518397a174a192a142a142a021a0a98053a851a8718387a1a381a08190818031
private theorem box17503_13_gram212_checked : box17503_13_gram212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram210_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram212_run (by decide +kernel)

def box17503_13_gram210 : Tree 11 := .split 8 0x53a882a5a38542a075a853a8a285a381 1 8 (116080718971593) box17503_13_gram211 box17503_13_gram212
private theorem box17503_13_gram210_checked : box17503_13_gram210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram208_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram210_run box17503_13_gram210_left_eq box17503_13_gram210_right_eq box17503_13_gram211_checked box17503_13_gram212_checked

def box17503_13_gram208 : Tree 11 := .split 10 0x619464a9a98097a174a1908191a4718387a1a081 8 10 (-187858038704700) box17503_13_gram209 box17503_13_gram210
private theorem box17503_13_gram208_checked : box17503_13_gram208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram202_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram208_run box17503_13_gram208_left_eq box17503_13_gram208_right_eq box17503_13_gram209_checked box17503_13_gram210_checked

def box17503_13_gram202 : Tree 11 := .split 10 0x908190a17481a041904184a1a981a08140818031 1 10 (88835589508000) box17503_13_gram203 box17503_13_gram208
private theorem box17503_13_gram202_checked : box17503_13_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram201_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram202_run box17503_13_gram202_left_eq box17503_13_gram202_right_eq box17503_13_gram203_checked box17503_13_gram208_checked

private def box17503_13_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram201_right.bind (run row17503Orientation.signs 8 0x619464a9a9809081a04190314031a38597819381438153a891a8718387a184a1a0818031))).map Grid.toRows)
private def box17503_13_gram213_run0 : Option (Grid 11) := box17503_13_gram213_run0Rows.map Grid.ofRows
private theorem box17503_13_gram213_run0_eq : (box17503_13_gram201_right.bind (run row17503Orientation.signs 8 0x619464a9a9809081a04190314031a38597819381438153a891a8718387a184a1a0818031)) = box17503_13_gram213_run0 := by decide +kernel

private def box17503_13_gram213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram213_run0.bind (run row17503Orientation.signs 8 0x619464a9a9809081a04190314031a38597819381))).map Grid.toRows)
private def box17503_13_gram213_run8 : Option (Grid 11) := box17503_13_gram213_run8Rows.map Grid.ofRows
private theorem box17503_13_gram213_run8_eq : (box17503_13_gram213_run0.bind (run row17503Orientation.signs 8 0x619464a9a9809081a04190314031a38597819381)) = box17503_13_gram213_run8 := by decide +kernel

private def box17503_13_gram213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram213_run8.bind (run row17503Orientation.signs 2 0x619464a9))).map Grid.toRows)
private def box17503_13_gram213_run16 : Option (Grid 11) := box17503_13_gram213_run16Rows.map Grid.ofRows
private theorem box17503_13_gram213_run16_eq : (box17503_13_gram213_run8.bind (run row17503Orientation.signs 2 0x619464a9)) = box17503_13_gram213_run16 := by decide +kernel

private theorem box17503_13_gram213_run : box17503_13_gram201_right.bind (run row17503Orientation.signs 18 0x619464a9a9809081a04190314031a38597819381438153a891a8718387a184a1a0818031) = box17503_13_gram213_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x619464a9a9809081a04190314031a38597819381438153a891a8718387a184a1a0818031 box17503_13_gram213_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x619464a9a9809081a04190314031a38597819381 box17503_13_gram213_run8_eq (box17503_13_gram213_run16_eq))

private def box17503_13_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram213_run16 0 0 1 10 (88835589508000) false).map Grid.toRows)
private def box17503_13_gram213_left : Option (Grid 11) := box17503_13_gram213_leftRows.map Grid.ofRows
private theorem box17503_13_gram213_left_eq : splitChild? row17503Orientation.signs box17503_13_gram213_run16 0 0 1 10 (88835589508000) false = box17503_13_gram213_left := by decide +kernel

private def box17503_13_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram213_run16 0 0 1 10 (88835589508000) true).map Grid.toRows)
private def box17503_13_gram213_right : Option (Grid 11) := box17503_13_gram213_rightRows.map Grid.ofRows
private theorem box17503_13_gram213_right_eq : splitChild? row17503Orientation.signs box17503_13_gram213_run16 0 0 1 10 (88835589508000) true = box17503_13_gram213_right := by decide +kernel

private def box17503_13_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram213_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041))).map Grid.toRows)
private def box17503_13_gram214_run0 : Option (Grid 11) := box17503_13_gram214_run0Rows.map Grid.ofRows
private theorem box17503_13_gram214_run0_eq : (box17503_13_gram213_left.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041)) = box17503_13_gram214_run0 := by decide +kernel

private def box17503_13_gram214_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram214_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a97296))).map Grid.toRows)
private def box17503_13_gram214_run8 : Option (Grid 11) := box17503_13_gram214_run8Rows.map Grid.ofRows
private theorem box17503_13_gram214_run8_eq : (box17503_13_gram214_run0.bind (run row17503Orientation.signs 8 0xa852a27182717261218061a982a5a671a27161a97296)) = box17503_13_gram214_run8 := by decide +kernel

private def box17503_13_gram214_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram214_run8.bind (run row17503Orientation.signs 3 0xa852a2718271))).map Grid.toRows)
private def box17503_13_gram214_run16 : Option (Grid 11) := box17503_13_gram214_run16Rows.map Grid.ofRows
private theorem box17503_13_gram214_run16_eq : (box17503_13_gram214_run8.bind (run row17503Orientation.signs 3 0xa852a2718271)) = box17503_13_gram214_run16 := by decide +kernel

private theorem box17503_13_gram214_run : box17503_13_gram213_left.bind (run row17503Orientation.signs 19 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041) = box17503_13_gram214_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041 box17503_13_gram214_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa852a27182717261218061a982a5a671a27161a97296 box17503_13_gram214_run8_eq (box17503_13_gram214_run16_eq))

def box17503_13_gram214 : Tree 11 := .close 19 0xa852a27182717261218061a982a5a671a27161a9729692a1a67121a061a9a69797a1a941a041
private theorem box17503_13_gram214_checked : box17503_13_gram214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram213_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram214_run (by decide +kernel)

private def box17503_13_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram213_right.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4718397a187a184a140a1a081a371a941))).map Grid.toRows)
private def box17503_13_gram215_run0 : Option (Grid 11) := box17503_13_gram215_run0Rows.map Grid.ofRows
private theorem box17503_13_gram215_run0_eq : (box17503_13_gram213_right.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4718397a187a184a140a1a081a371a941)) = box17503_13_gram215_run0 := by decide +kernel

private def box17503_13_gram215_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram215_run0.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4))).map Grid.toRows)
private def box17503_13_gram215_run8 : Option (Grid 11) := box17503_13_gram215_run8Rows.map Grid.ofRows
private theorem box17503_13_gram215_run8_eq : (box17503_13_gram215_run0.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4)) = box17503_13_gram215_run8 := by decide +kernel

private def box17503_13_gram215_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram215_run8.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a941))).map Grid.toRows)
private def box17503_13_gram215_run16 : Option (Grid 11) := box17503_13_gram215_run16Rows.map Grid.ofRows
private theorem box17503_13_gram215_run16_eq : (box17503_13_gram215_run8.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a941)) = box17503_13_gram215_run16 := by decide +kernel

private def box17503_13_gram215_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram215_run16.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a39851987296))).map Grid.toRows)
private def box17503_13_gram215_run24 : Option (Grid 11) := box17503_13_gram215_run24Rows.map Grid.ofRows
private theorem box17503_13_gram215_run24_eq : (box17503_13_gram215_run16.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a39851987296)) = box17503_13_gram215_run24 := by decide +kernel

private def box17503_13_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram215_run24.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1))).map Grid.toRows)
private def box17503_13_gram215_run32 : Option (Grid 11) := box17503_13_gram215_run32Rows.map Grid.ofRows
private theorem box17503_13_gram215_run32_eq : (box17503_13_gram215_run24.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1)) = box17503_13_gram215_run32 := by decide +kernel

private def box17503_13_gram215_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram215_run32.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a6718671))).map Grid.toRows)
private def box17503_13_gram215_run40 : Option (Grid 11) := box17503_13_gram215_run40Rows.map Grid.ofRows
private theorem box17503_13_gram215_run40_eq : (box17503_13_gram215_run32.bind (run row17503Orientation.signs 8 0x8690862060a982a59062605292a160a1a6718671)) = box17503_13_gram215_run40 := by decide +kernel

private def box17503_13_gram215_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram215_run40.bind (run row17503Orientation.signs 2 0x86908620))).map Grid.toRows)
private def box17503_13_gram215_run48 : Option (Grid 11) := box17503_13_gram215_run48Rows.map Grid.ofRows
private theorem box17503_13_gram215_run48_eq : (box17503_13_gram215_run40.bind (run row17503Orientation.signs 2 0x86908620)) = box17503_13_gram215_run48 := by decide +kernel

private theorem box17503_13_gram215_run : box17503_13_gram213_right.bind (run row17503Orientation.signs 50 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4718397a187a184a140a1a081a371a941) = box17503_13_gram215_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4718397a187a184a140a1a081a371a941 box17503_13_gram215_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4 box17503_13_gram215_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a941 box17503_13_gram215_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a39851987296 box17503_13_gram215_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1 box17503_13_gram215_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x8690862060a982a59062605292a160a1a6718671 box17503_13_gram215_run40_eq (box17503_13_gram215_run48_eq))))))

def box17503_13_gram215 : Tree 11 := .close 50 0x8690862060a982a59062605292a160a1a67186716571a271726121a061a9504375a154a1a671a031403161a953a8a3985198729695a392a1938143819081a671a371a94121a061a975a853a891a851a8a69791a4718397a187a184a140a1a081a371a941
private theorem box17503_13_gram215_checked : box17503_13_gram215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram213_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram215_run (by decide +kernel)

def box17503_13_gram213 : Tree 11 := .split 18 0x619464a9a9809081a04190314031a38597819381438153a891a8718387a184a1a0818031 1 10 (88835589508000) box17503_13_gram214 box17503_13_gram215
private theorem box17503_13_gram213_checked : box17503_13_gram213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram201_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram213_run box17503_13_gram213_left_eq box17503_13_gram213_right_eq box17503_13_gram214_checked box17503_13_gram215_checked

def box17503_13_gram201 : Tree 11 := .split 2 0x95a891a8 1 8 (128102879811978) box17503_13_gram202 box17503_13_gram213
theorem box17503_13_gram201_checked : box17503_13_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram200_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram201_run box17503_13_gram201_left_eq box17503_13_gram201_right_eq box17503_13_gram202_checked box17503_13_gram213_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
