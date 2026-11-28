module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_7_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram605_left.bind (run row17503Orientation.signs 2 0x82a584a1))).map Grid.toRows)
private def box17503_7_gram606_run0 : Option (Grid 11) := box17503_7_gram606_run0Rows.map Grid.ofRows
private theorem box17503_7_gram606_run0_eq : (box17503_7_gram605_left.bind (run row17503Orientation.signs 2 0x82a584a1)) = box17503_7_gram606_run0 := by decide +kernel

private theorem box17503_7_gram606_run : box17503_7_gram605_left.bind (run row17503Orientation.signs 2 0x82a584a1) = box17503_7_gram606_run0 :=
  box17503_7_gram606_run0_eq

private def box17503_7_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram606_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram606_left : Option (Grid 11) := box17503_7_gram606_leftRows.map Grid.ofRows
private theorem box17503_7_gram606_left_eq : splitChild? row17503Orientation.signs box17503_7_gram606_run0 0 0 1 8 (123978338667382) false = box17503_7_gram606_left := by decide +kernel

private def box17503_7_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram606_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram606_right : Option (Grid 11) := box17503_7_gram606_rightRows.map Grid.ofRows
private theorem box17503_7_gram606_right_eq : splitChild? row17503Orientation.signs box17503_7_gram606_run0 0 0 1 8 (123978338667382) true = box17503_7_gram606_right := by decide +kernel

private def box17503_7_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram606_left.bind (run row17503Orientation.signs 2 0x40818031))).map Grid.toRows)
private def box17503_7_gram607_run0 : Option (Grid 11) := box17503_7_gram607_run0Rows.map Grid.ofRows
private theorem box17503_7_gram607_run0_eq : (box17503_7_gram606_left.bind (run row17503Orientation.signs 2 0x40818031)) = box17503_7_gram607_run0 := by decide +kernel

private theorem box17503_7_gram607_run : box17503_7_gram606_left.bind (run row17503Orientation.signs 2 0x40818031) = box17503_7_gram607_run0 :=
  box17503_7_gram607_run0_eq

private def box17503_7_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram607_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram607_left : Option (Grid 11) := box17503_7_gram607_leftRows.map Grid.ofRows
private theorem box17503_7_gram607_left_eq : splitChild? row17503Orientation.signs box17503_7_gram607_run0 0 0 1 10 (134299832650932) false = box17503_7_gram607_left := by decide +kernel

private def box17503_7_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram607_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram607_right : Option (Grid 11) := box17503_7_gram607_rightRows.map Grid.ofRows
private theorem box17503_7_gram607_right_eq : splitChild? row17503Orientation.signs box17503_7_gram607_run0 0 0 1 10 (134299832650932) true = box17503_7_gram607_right := by decide +kernel

private def box17503_7_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram607_left.bind (run row17503Orientation.signs 3 0xa041408184a1))).map Grid.toRows)
private def box17503_7_gram608_run0 : Option (Grid 11) := box17503_7_gram608_run0Rows.map Grid.ofRows
private theorem box17503_7_gram608_run0_eq : (box17503_7_gram607_left.bind (run row17503Orientation.signs 3 0xa041408184a1)) = box17503_7_gram608_run0 := by decide +kernel

private theorem box17503_7_gram608_run : box17503_7_gram607_left.bind (run row17503Orientation.signs 3 0xa041408184a1) = box17503_7_gram608_run0 :=
  box17503_7_gram608_run0_eq

private def box17503_7_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram608_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram608_left : Option (Grid 11) := box17503_7_gram608_leftRows.map Grid.ofRows
private theorem box17503_7_gram608_left_eq : splitChild? row17503Orientation.signs box17503_7_gram608_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram608_left := by decide +kernel

private def box17503_7_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram608_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram608_right : Option (Grid 11) := box17503_7_gram608_rightRows.map Grid.ofRows
private theorem box17503_7_gram608_right_eq : splitChild? row17503Orientation.signs box17503_7_gram608_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram608_right := by decide +kernel

private def box17503_7_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram608_left.bind (run row17503Orientation.signs 8 0x605254a142a050a882a5a28584a1a981a081))).map Grid.toRows)
private def box17503_7_gram609_run0 : Option (Grid 11) := box17503_7_gram609_run0Rows.map Grid.ofRows
private theorem box17503_7_gram609_run0_eq : (box17503_7_gram608_left.bind (run row17503Orientation.signs 8 0x605254a142a050a882a5a28584a1a981a081)) = box17503_7_gram609_run0 := by decide +kernel

private def box17503_7_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram609_run0.bind (run row17503Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17503_7_gram609_run8 : Option (Grid 11) := box17503_7_gram609_run8Rows.map Grid.ofRows
private theorem box17503_7_gram609_run8_eq : (box17503_7_gram609_run0.bind (run row17503Orientation.signs 1 0x6052)) = box17503_7_gram609_run8 := by decide +kernel

private theorem box17503_7_gram609_run : box17503_7_gram608_left.bind (run row17503Orientation.signs 9 0x605254a142a050a882a5a28584a1a981a081) = box17503_7_gram609_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x605254a142a050a882a5a28584a1a981a081 box17503_7_gram609_run0_eq (box17503_7_gram609_run8_eq)

private def box17503_7_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram609_run8 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram609_left : Option (Grid 11) := box17503_7_gram609_leftRows.map Grid.ofRows
private theorem box17503_7_gram609_left_eq : splitChild? row17503Orientation.signs box17503_7_gram609_run8 0 0 1 8 (111698619368893) false = box17503_7_gram609_left := by decide +kernel

private def box17503_7_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram609_run8 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram609_right : Option (Grid 11) := box17503_7_gram609_rightRows.map Grid.ofRows
private theorem box17503_7_gram609_right_eq : splitChild? row17503Orientation.signs box17503_7_gram609_run8 0 0 1 8 (111698619368893) true = box17503_7_gram609_right := by decide +kernel

private def box17503_7_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram609_left.bind (run row17503Orientation.signs 8 0x42969281648042802180825484a192a14281408180312180))).map Grid.toRows)
private def box17503_7_gram610_run0 : Option (Grid 11) := box17503_7_gram610_run0Rows.map Grid.ofRows
private theorem box17503_7_gram610_run0_eq : (box17503_7_gram609_left.bind (run row17503Orientation.signs 8 0x42969281648042802180825484a192a14281408180312180)) = box17503_7_gram610_run0 := by decide +kernel

private def box17503_7_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram610_run0.bind (run row17503Orientation.signs 4 0x4296928164804280))).map Grid.toRows)
private def box17503_7_gram610_run8 : Option (Grid 11) := box17503_7_gram610_run8Rows.map Grid.ofRows
private theorem box17503_7_gram610_run8_eq : (box17503_7_gram610_run0.bind (run row17503Orientation.signs 4 0x4296928164804280)) = box17503_7_gram610_run8 := by decide +kernel

private theorem box17503_7_gram610_run : box17503_7_gram609_left.bind (run row17503Orientation.signs 12 0x42969281648042802180825484a192a14281408180312180) = box17503_7_gram610_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x42969281648042802180825484a192a14281408180312180 box17503_7_gram610_run0_eq (box17503_7_gram610_run8_eq)

def box17503_7_gram610 : Tree 11 := .close 12 0x42969281648042802180825484a192a14281408180312180
private theorem box17503_7_gram610_checked : box17503_7_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram609_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram610_run (by decide +kernel)

private def box17503_7_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram609_right.bind (run row17503Orientation.signs 8 0x8420429692a1428140816480218091a884a18031))).map Grid.toRows)
private def box17503_7_gram611_run0 : Option (Grid 11) := box17503_7_gram611_run0Rows.map Grid.ofRows
private theorem box17503_7_gram611_run0_eq : (box17503_7_gram609_right.bind (run row17503Orientation.signs 8 0x8420429692a1428140816480218091a884a18031)) = box17503_7_gram611_run0 := by decide +kernel

private def box17503_7_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram611_run0.bind (run row17503Orientation.signs 2 0x84204296))).map Grid.toRows)
private def box17503_7_gram611_run8 : Option (Grid 11) := box17503_7_gram611_run8Rows.map Grid.ofRows
private theorem box17503_7_gram611_run8_eq : (box17503_7_gram611_run0.bind (run row17503Orientation.signs 2 0x84204296)) = box17503_7_gram611_run8 := by decide +kernel

private theorem box17503_7_gram611_run : box17503_7_gram609_right.bind (run row17503Orientation.signs 10 0x8420429692a1428140816480218091a884a18031) = box17503_7_gram611_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8420429692a1428140816480218091a884a18031 box17503_7_gram611_run0_eq (box17503_7_gram611_run8_eq)

def box17503_7_gram611 : Tree 11 := .close 10 0x8420429692a1428140816480218091a884a18031
private theorem box17503_7_gram611_checked : box17503_7_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram609_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram611_run (by decide +kernel)

def box17503_7_gram609 : Tree 11 := .split 9 0x605254a142a050a882a5a28584a1a981a081 1 8 (111698619368893) box17503_7_gram610 box17503_7_gram611
private theorem box17503_7_gram609_checked : box17503_7_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram608_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram609_run box17503_7_gram609_left_eq box17503_7_gram609_right_eq box17503_7_gram610_checked box17503_7_gram611_checked

private def box17503_7_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram608_right.bind (run row17503Orientation.signs 8 0x904184a06052a25191a851a850a8a081))).map Grid.toRows)
private def box17503_7_gram612_run0 : Option (Grid 11) := box17503_7_gram612_run0Rows.map Grid.ofRows
private theorem box17503_7_gram612_run0_eq : (box17503_7_gram608_right.bind (run row17503Orientation.signs 8 0x904184a06052a25191a851a850a8a081)) = box17503_7_gram612_run0 := by decide +kernel

private theorem box17503_7_gram612_run : box17503_7_gram608_right.bind (run row17503Orientation.signs 8 0x904184a06052a25191a851a850a8a081) = box17503_7_gram612_run0 :=
  box17503_7_gram612_run0_eq

private def box17503_7_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram612_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram612_left : Option (Grid 11) := box17503_7_gram612_leftRows.map Grid.ofRows
private theorem box17503_7_gram612_left_eq : splitChild? row17503Orientation.signs box17503_7_gram612_run0 0 0 1 8 (111698619368893) false = box17503_7_gram612_left := by decide +kernel

private def box17503_7_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram612_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram612_right : Option (Grid 11) := box17503_7_gram612_rightRows.map Grid.ofRows
private theorem box17503_7_gram612_right_eq : splitChild? row17503Orientation.signs box17503_7_gram612_run0 0 0 1 8 (111698619368893) true = box17503_7_gram612_right := by decide +kernel

private def box17503_7_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram612_left.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a28190814081a25182a0a9809580648021809184908484a190a1a981a0818031))).map Grid.toRows)
private def box17503_7_gram613_run0 : Option (Grid 11) := box17503_7_gram613_run0Rows.map Grid.ofRows
private theorem box17503_7_gram613_run0_eq : (box17503_7_gram612_left.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a28190814081a25182a0a9809580648021809184908484a190a1a981a0818031)) = box17503_7_gram613_run0 := by decide +kernel

private def box17503_7_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram613_run0.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a28190814081a25182a0a98095806480))).map Grid.toRows)
private def box17503_7_gram613_run8 : Option (Grid 11) := box17503_7_gram613_run8Rows.map Grid.ofRows
private theorem box17503_7_gram613_run8_eq : (box17503_7_gram613_run0.bind (run row17503Orientation.signs 8 0x2096609460848692905292a1a28190814081a25182a0a98095806480)) = box17503_7_gram613_run8 := by decide +kernel

private def box17503_7_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram613_run8.bind (run row17503Orientation.signs 6 0x2096609460848692905292a1))).map Grid.toRows)
private def box17503_7_gram613_run16 : Option (Grid 11) := box17503_7_gram613_run16Rows.map Grid.ofRows
private theorem box17503_7_gram613_run16_eq : (box17503_7_gram613_run8.bind (run row17503Orientation.signs 6 0x2096609460848692905292a1)) = box17503_7_gram613_run16 := by decide +kernel

private theorem box17503_7_gram613_run : box17503_7_gram612_left.bind (run row17503Orientation.signs 22 0x2096609460848692905292a1a28190814081a25182a0a9809580648021809184908484a190a1a981a0818031) = box17503_7_gram613_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x2096609460848692905292a1a28190814081a25182a0a9809580648021809184908484a190a1a981a0818031 box17503_7_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x2096609460848692905292a1a28190814081a25182a0a98095806480 box17503_7_gram613_run8_eq (box17503_7_gram613_run16_eq))

def box17503_7_gram613 : Tree 11 := .close 22 0x2096609460848692905292a1a28190814081a25182a0a9809580648021809184908484a190a1a981a0818031
private theorem box17503_7_gram613_checked : box17503_7_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram612_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram613_run (by decide +kernel)

private def box17503_7_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram612_right.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25142a0a98064802180215091a851a884a140818031))).map Grid.toRows)
private def box17503_7_gram614_run0 : Option (Grid 11) := box17503_7_gram614_run0Rows.map Grid.ofRows
private theorem box17503_7_gram614_run0_eq : (box17503_7_gram612_right.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25142a0a98064802180215091a851a884a140818031)) = box17503_7_gram614_run0 := by decide +kernel

private def box17503_7_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram614_run0.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25142a0a980))).map Grid.toRows)
private def box17503_7_gram614_run8 : Option (Grid 11) := box17503_7_gram614_run8Rows.map Grid.ofRows
private theorem box17503_7_gram614_run8_eq : (box17503_7_gram614_run0.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25142a0a980)) = box17503_7_gram614_run8 := by decide +kernel

private theorem box17503_7_gram614_run : box17503_7_gram612_right.bind (run row17503Orientation.signs 16 0x8420429692a142a14081a25142a0a98064802180215091a851a884a140818031) = box17503_7_gram614_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8420429692a142a14081a25142a0a98064802180215091a851a884a140818031 box17503_7_gram614_run0_eq (box17503_7_gram614_run8_eq)

def box17503_7_gram614 : Tree 11 := .close 16 0x8420429692a142a14081a25142a0a98064802180215091a851a884a140818031
private theorem box17503_7_gram614_checked : box17503_7_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram612_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram614_run (by decide +kernel)

def box17503_7_gram612 : Tree 11 := .split 8 0x904184a06052a25191a851a850a8a081 1 8 (111698619368893) box17503_7_gram613 box17503_7_gram614
private theorem box17503_7_gram612_checked : box17503_7_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram608_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram612_run box17503_7_gram612_left_eq box17503_7_gram612_right_eq box17503_7_gram613_checked box17503_7_gram614_checked

def box17503_7_gram608 : Tree 11 := .split 3 0xa041408184a1 8 10 (-134299832650934) box17503_7_gram609 box17503_7_gram612
private theorem box17503_7_gram608_checked : box17503_7_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram607_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram608_run box17503_7_gram608_left_eq box17503_7_gram608_right_eq box17503_7_gram609_checked box17503_7_gram612_checked

private def box17503_7_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram607_right.bind (run row17503Orientation.signs 5 0x9031938191a451a4a041))).map Grid.toRows)
private def box17503_7_gram615_run0 : Option (Grid 11) := box17503_7_gram615_run0Rows.map Grid.ofRows
private theorem box17503_7_gram615_run0_eq : (box17503_7_gram607_right.bind (run row17503Orientation.signs 5 0x9031938191a451a4a041)) = box17503_7_gram615_run0 := by decide +kernel

private theorem box17503_7_gram615_run : box17503_7_gram607_right.bind (run row17503Orientation.signs 5 0x9031938191a451a4a041) = box17503_7_gram615_run0 :=
  box17503_7_gram615_run0_eq

private def box17503_7_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram615_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram615_left : Option (Grid 11) := box17503_7_gram615_leftRows.map Grid.ofRows
private theorem box17503_7_gram615_left_eq : splitChild? row17503Orientation.signs box17503_7_gram615_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram615_left := by decide +kernel

private def box17503_7_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram615_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram615_right : Option (Grid 11) := box17503_7_gram615_rightRows.map Grid.ofRows
private theorem box17503_7_gram615_right_eq : splitChild? row17503Orientation.signs box17503_7_gram615_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram615_right := by decide +kernel

private def box17503_7_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram615_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a285))).map Grid.toRows)
private def box17503_7_gram616_run0 : Option (Grid 11) := box17503_7_gram616_run0Rows.map Grid.ofRows
private theorem box17503_7_gram616_run0_eq : (box17503_7_gram615_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a285)) = box17503_7_gram616_run0 := by decide +kernel

private theorem box17503_7_gram616_run : box17503_7_gram615_left.bind (run row17503Orientation.signs 4 0x53a891a882a5a285) = box17503_7_gram616_run0 :=
  box17503_7_gram616_run0_eq

private def box17503_7_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram616_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram616_left : Option (Grid 11) := box17503_7_gram616_leftRows.map Grid.ofRows
private theorem box17503_7_gram616_left_eq : splitChild? row17503Orientation.signs box17503_7_gram616_run0 0 0 1 8 (111698619368893) false = box17503_7_gram616_left := by decide +kernel

private def box17503_7_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram616_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram616_right : Option (Grid 11) := box17503_7_gram616_rightRows.map Grid.ofRows
private theorem box17503_7_gram616_right_eq : splitChild? row17503Orientation.signs box17503_7_gram616_run0 0 0 1 8 (111698619368893) true = box17503_7_gram616_right := by decide +kernel

private def box17503_7_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram616_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a14081a25182a0a9809580218051a850a884a1a08190818031))).map Grid.toRows)
private def box17503_7_gram617_run0 : Option (Grid 11) := box17503_7_gram617_run0Rows.map Grid.ofRows
private theorem box17503_7_gram617_run0_eq : (box17503_7_gram616_left.bind (run row17503Orientation.signs 8 0xa940a920a285905292a14081a25182a0a9809580218051a850a884a1a08190818031)) = box17503_7_gram617_run0 := by decide +kernel

private def box17503_7_gram617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram617_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a14081a25182a0a980))).map Grid.toRows)
private def box17503_7_gram617_run8 : Option (Grid 11) := box17503_7_gram617_run8Rows.map Grid.ofRows
private theorem box17503_7_gram617_run8_eq : (box17503_7_gram617_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905292a14081a25182a0a980)) = box17503_7_gram617_run8 := by decide +kernel

private def box17503_7_gram617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram617_run8.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_7_gram617_run16 : Option (Grid 11) := box17503_7_gram617_run16Rows.map Grid.ofRows
private theorem box17503_7_gram617_run16_eq : (box17503_7_gram617_run8.bind (run row17503Orientation.signs 1 0xa940)) = box17503_7_gram617_run16 := by decide +kernel

private theorem box17503_7_gram617_run : box17503_7_gram616_left.bind (run row17503Orientation.signs 17 0xa940a920a285905292a14081a25182a0a9809580218051a850a884a1a08190818031) = box17503_7_gram617_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa940a920a285905292a14081a25182a0a9809580218051a850a884a1a08190818031 box17503_7_gram617_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a285905292a14081a25182a0a980 box17503_7_gram617_run8_eq (box17503_7_gram617_run16_eq))

def box17503_7_gram617 : Tree 11 := .close 17 0xa940a920a285905292a14081a25182a0a9809580218051a850a884a1a08190818031
private theorem box17503_7_gram617_checked : box17503_7_gram617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram616_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram617_run (by decide +kernel)

private def box17503_7_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram616_right.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a8519895a3718387a184a1a981a38193818031))).map Grid.toRows)
private def box17503_7_gram618_run0 : Option (Grid 11) := box17503_7_gram618_run0Rows.map Grid.ofRows
private theorem box17503_7_gram618_run0_eq : (box17503_7_gram616_right.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a8519895a3718387a184a1a981a38193818031)) = box17503_7_gram618_run0 := by decide +kernel

private def box17503_7_gram618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram618_run0.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a85198))).map Grid.toRows)
private def box17503_7_gram618_run8 : Option (Grid 11) := box17503_7_gram618_run8Rows.map Grid.ofRows
private theorem box17503_7_gram618_run8_eq : (box17503_7_gram618_run0.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a85198)) = box17503_7_gram618_run8 := by decide +kernel

private def box17503_7_gram618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram618_run8.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a19781))).map Grid.toRows)
private def box17503_7_gram618_run16 : Option (Grid 11) := box17503_7_gram618_run16Rows.map Grid.ofRows
private theorem box17503_7_gram618_run16_eq : (box17503_7_gram618_run8.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a19781)) = box17503_7_gram618_run16 := by decide +kernel

private def box17503_7_gram618_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram618_run16.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a2517251872175213210))).map Grid.toRows)
private def box17503_7_gram618_run24 : Option (Grid 11) := box17503_7_gram618_run24Rows.map Grid.ofRows
private theorem box17503_7_gram618_run24_eq : (box17503_7_gram618_run16.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a2517251872175213210)) = box17503_7_gram618_run24 := by decide +kernel

private def box17503_7_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram618_run24.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a1))).map Grid.toRows)
private def box17503_7_gram618_run32 : Option (Grid 11) := box17503_7_gram618_run32Rows.map Grid.ofRows
private theorem box17503_7_gram618_run32_eq : (box17503_7_gram618_run24.bind (run row17503Orientation.signs 8 0x217672a5a28521756194718364536592637291729762615275a154a1)) = box17503_7_gram618_run32 := by decide +kernel

private def box17503_7_gram618_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram618_run32.bind (run row17503Orientation.signs 6 0x217672a5a285217561947183))).map Grid.toRows)
private def box17503_7_gram618_run40 : Option (Grid 11) := box17503_7_gram618_run40Rows.map Grid.ofRows
private theorem box17503_7_gram618_run40_eq : (box17503_7_gram618_run32.bind (run row17503Orientation.signs 6 0x217672a5a285217561947183)) = box17503_7_gram618_run40 := by decide +kernel

private theorem box17503_7_gram618_run : box17503_7_gram616_right.bind (run row17503Orientation.signs 46 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a8519895a3718387a184a1a981a38193818031) = box17503_7_gram618_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a8519895a3718387a184a1a981a38193818031 box17503_7_gram618_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a85198 box17503_7_gram618_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a19781 box17503_7_gram618_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a2517251872175213210 box17503_7_gram618_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x217672a5a28521756194718364536592637291729762615275a154a1 box17503_7_gram618_run32_eq (box17503_7_gram618_run40_eq)))))

def box17503_7_gram618 : Tree 11 := .close 46 0x217672a5a28521756194718364536592637291729762615275a154a192a1a2718271a251725187217521321051987296954397a175a154a192a197814381a251218075a853a891a851a8519895a3718387a184a1a981a38193818031
private theorem box17503_7_gram618_checked : box17503_7_gram618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram616_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram618_run (by decide +kernel)

def box17503_7_gram616 : Tree 11 := .split 4 0x53a891a882a5a285 1 8 (111698619368893) box17503_7_gram617 box17503_7_gram618
private theorem box17503_7_gram616_checked : box17503_7_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram615_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram616_run box17503_7_gram616_left_eq box17503_7_gram616_right_eq box17503_7_gram617_checked box17503_7_gram618_checked

private def box17503_7_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram615_right.bind (run row17503Orientation.signs 6 0x605250a8a081a041408184a1))).map Grid.toRows)
private def box17503_7_gram619_run0 : Option (Grid 11) := box17503_7_gram619_run0Rows.map Grid.ofRows
private theorem box17503_7_gram619_run0_eq : (box17503_7_gram615_right.bind (run row17503Orientation.signs 6 0x605250a8a081a041408184a1)) = box17503_7_gram619_run0 := by decide +kernel

private theorem box17503_7_gram619_run : box17503_7_gram615_right.bind (run row17503Orientation.signs 6 0x605250a8a081a041408184a1) = box17503_7_gram619_run0 :=
  box17503_7_gram619_run0_eq

private def box17503_7_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram619_run0 0 0 1 8 (111698619368893) false).map Grid.toRows)
private def box17503_7_gram619_left : Option (Grid 11) := box17503_7_gram619_leftRows.map Grid.ofRows
private theorem box17503_7_gram619_left_eq : splitChild? row17503Orientation.signs box17503_7_gram619_run0 0 0 1 8 (111698619368893) false = box17503_7_gram619_left := by decide +kernel

private def box17503_7_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram619_run0 0 0 1 8 (111698619368893) true).map Grid.toRows)
private def box17503_7_gram619_right : Option (Grid 11) := box17503_7_gram619_rightRows.map Grid.ofRows
private theorem box17503_7_gram619_right_eq : splitChild? row17503Orientation.signs box17503_7_gram619_run0 0 0 1 8 (111698619368893) true = box17503_7_gram619_right := by decide +kernel

private def box17503_7_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram619_left.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25142a0a98064802180a25051a850a884a1a0818031))).map Grid.toRows)
private def box17503_7_gram620_run0 : Option (Grid 11) := box17503_7_gram620_run0Rows.map Grid.ofRows
private theorem box17503_7_gram620_run0_eq : (box17503_7_gram619_left.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25142a0a98064802180a25051a850a884a1a0818031)) = box17503_7_gram620_run0 := by decide +kernel

private def box17503_7_gram620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram620_run0.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25142a0a980))).map Grid.toRows)
private def box17503_7_gram620_run8 : Option (Grid 11) := box17503_7_gram620_run8Rows.map Grid.ofRows
private theorem box17503_7_gram620_run8_eq : (box17503_7_gram620_run0.bind (run row17503Orientation.signs 8 0x8420429692a142814081a25142a0a980)) = box17503_7_gram620_run8 := by decide +kernel

private theorem box17503_7_gram620_run : box17503_7_gram619_left.bind (run row17503Orientation.signs 16 0x8420429692a142814081a25142a0a98064802180a25051a850a884a1a0818031) = box17503_7_gram620_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8420429692a142814081a25142a0a98064802180a25051a850a884a1a0818031 box17503_7_gram620_run0_eq (box17503_7_gram620_run8_eq)

def box17503_7_gram620 : Tree 11 := .close 16 0x8420429692a142814081a25142a0a98064802180a25051a850a884a1a0818031
private theorem box17503_7_gram620_checked : box17503_7_gram620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram619_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram620_run (by decide +kernel)

private def box17503_7_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram619_right.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25182a042a0a98064802180a250215091a851a850a884a1a08140818031))).map Grid.toRows)
private def box17503_7_gram621_run0 : Option (Grid 11) := box17503_7_gram621_run0Rows.map Grid.ofRows
private theorem box17503_7_gram621_run0_eq : (box17503_7_gram619_right.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25182a042a0a98064802180a250215091a851a850a884a1a08140818031)) = box17503_7_gram621_run0 := by decide +kernel

private def box17503_7_gram621_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram621_run0.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25182a042a0a98064802180a250))).map Grid.toRows)
private def box17503_7_gram621_run8 : Option (Grid 11) := box17503_7_gram621_run8Rows.map Grid.ofRows
private theorem box17503_7_gram621_run8_eq : (box17503_7_gram621_run0.bind (run row17503Orientation.signs 8 0x8420429692a142a14081a25182a042a0a98064802180a250)) = box17503_7_gram621_run8 := by decide +kernel

private def box17503_7_gram621_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram621_run8.bind (run row17503Orientation.signs 4 0x8420429692a142a1))).map Grid.toRows)
private def box17503_7_gram621_run16 : Option (Grid 11) := box17503_7_gram621_run16Rows.map Grid.ofRows
private theorem box17503_7_gram621_run16_eq : (box17503_7_gram621_run8.bind (run row17503Orientation.signs 4 0x8420429692a142a1)) = box17503_7_gram621_run16 := by decide +kernel

private theorem box17503_7_gram621_run : box17503_7_gram619_right.bind (run row17503Orientation.signs 20 0x8420429692a142a14081a25182a042a0a98064802180a250215091a851a850a884a1a08140818031) = box17503_7_gram621_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x8420429692a142a14081a25182a042a0a98064802180a250215091a851a850a884a1a08140818031 box17503_7_gram621_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x8420429692a142a14081a25182a042a0a98064802180a250 box17503_7_gram621_run8_eq (box17503_7_gram621_run16_eq))

def box17503_7_gram621 : Tree 11 := .close 20 0x8420429692a142a14081a25182a042a0a98064802180a250215091a851a850a884a1a08140818031
private theorem box17503_7_gram621_checked : box17503_7_gram621.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram619_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram621_run (by decide +kernel)

def box17503_7_gram619 : Tree 11 := .split 6 0x605250a8a081a041408184a1 1 8 (111698619368893) box17503_7_gram620 box17503_7_gram621
private theorem box17503_7_gram619_checked : box17503_7_gram619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram615_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram619_run box17503_7_gram619_left_eq box17503_7_gram619_right_eq box17503_7_gram620_checked box17503_7_gram621_checked

def box17503_7_gram615 : Tree 11 := .split 5 0x9031938191a451a4a041 8 10 (-134299832650934) box17503_7_gram616 box17503_7_gram619
private theorem box17503_7_gram615_checked : box17503_7_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram607_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram615_run box17503_7_gram615_left_eq box17503_7_gram615_right_eq box17503_7_gram616_checked box17503_7_gram619_checked

def box17503_7_gram607 : Tree 11 := .split 2 0x40818031 1 10 (134299832650932) box17503_7_gram608 box17503_7_gram615
private theorem box17503_7_gram607_checked : box17503_7_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram606_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram607_run box17503_7_gram607_left_eq box17503_7_gram607_right_eq box17503_7_gram608_checked box17503_7_gram615_checked

private def box17503_7_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram606_right.bind (run row17503Orientation.signs 2 0x9381a081))).map Grid.toRows)
private def box17503_7_gram622_run0 : Option (Grid 11) := box17503_7_gram622_run0Rows.map Grid.ofRows
private theorem box17503_7_gram622_run0_eq : (box17503_7_gram606_right.bind (run row17503Orientation.signs 2 0x9381a081)) = box17503_7_gram622_run0 := by decide +kernel

private theorem box17503_7_gram622_run : box17503_7_gram606_right.bind (run row17503Orientation.signs 2 0x9381a081) = box17503_7_gram622_run0 :=
  box17503_7_gram622_run0_eq

private def box17503_7_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram622_run0 0 0 1 10 (134299832650932) false).map Grid.toRows)
private def box17503_7_gram622_left : Option (Grid 11) := box17503_7_gram622_leftRows.map Grid.ofRows
private theorem box17503_7_gram622_left_eq : splitChild? row17503Orientation.signs box17503_7_gram622_run0 0 0 1 10 (134299832650932) false = box17503_7_gram622_left := by decide +kernel

private def box17503_7_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram622_run0 0 0 1 10 (134299832650932) true).map Grid.toRows)
private def box17503_7_gram622_right : Option (Grid 11) := box17503_7_gram622_rightRows.map Grid.ofRows
private theorem box17503_7_gram622_right_eq : splitChild? row17503Orientation.signs box17503_7_gram622_run0 0 0 1 10 (134299832650932) true = box17503_7_gram622_right := by decide +kernel

private def box17503_7_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram622_left.bind (run row17503Orientation.signs 3 0x438184a140a1))).map Grid.toRows)
private def box17503_7_gram623_run0 : Option (Grid 11) := box17503_7_gram623_run0Rows.map Grid.ofRows
private theorem box17503_7_gram623_run0_eq : (box17503_7_gram622_left.bind (run row17503Orientation.signs 3 0x438184a140a1)) = box17503_7_gram623_run0 := by decide +kernel

private theorem box17503_7_gram623_run : box17503_7_gram622_left.bind (run row17503Orientation.signs 3 0x438184a140a1) = box17503_7_gram623_run0 :=
  box17503_7_gram623_run0_eq

private def box17503_7_gram623_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram623_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram623_left : Option (Grid 11) := box17503_7_gram623_leftRows.map Grid.ofRows
private theorem box17503_7_gram623_left_eq : splitChild? row17503Orientation.signs box17503_7_gram623_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram623_left := by decide +kernel

private def box17503_7_gram623_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram623_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram623_right : Option (Grid 11) := box17503_7_gram623_rightRows.map Grid.ofRows
private theorem box17503_7_gram623_right_eq : splitChild? row17503Orientation.signs box17503_7_gram623_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram623_right := by decide +kernel

private def box17503_7_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram623_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371903175a891a851a87483718387a184a1))).map Grid.toRows)
private def box17503_7_gram624_run0 : Option (Grid 11) := box17503_7_gram624_run0Rows.map Grid.ofRows
private theorem box17503_7_gram624_run0_eq : (box17503_7_gram623_left.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371903175a891a851a87483718387a184a1)) = box17503_7_gram624_run0 := by decide +kernel

private def box17503_7_gram624_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram624_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371))).map Grid.toRows)
private def box17503_7_gram624_run8 : Option (Grid 11) := box17503_7_gram624_run8Rows.map Grid.ofRows
private theorem box17503_7_gram624_run8_eq : (box17503_7_gram624_run0.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371)) = box17503_7_gram624_run8 := by decide +kernel

private def box17503_7_gram624_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram624_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151986194))).map Grid.toRows)
private def box17503_7_gram624_run16 : Option (Grid 11) := box17503_7_gram624_run16Rows.map Grid.ofRows
private theorem box17503_7_gram624_run16_eq : (box17503_7_gram624_run8.bind (run row17503Orientation.signs 8 0x5198954354a15198954354a15198954354a15198954354a151986194)) = box17503_7_gram624_run16 := by decide +kernel

private def box17503_7_gram624_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram624_run16.bind (run row17503Orientation.signs 6 0x5198954354a15198954354a1))).map Grid.toRows)
private def box17503_7_gram624_run24 : Option (Grid 11) := box17503_7_gram624_run24Rows.map Grid.ofRows
private theorem box17503_7_gram624_run24_eq : (box17503_7_gram624_run16.bind (run row17503Orientation.signs 6 0x5198954354a15198954354a1)) = box17503_7_gram624_run24 := by decide +kernel

private theorem box17503_7_gram624_run : box17503_7_gram623_left.bind (run row17503Orientation.signs 30 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371903175a891a851a87483718387a184a1) = box17503_7_gram624_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371903175a891a851a87483718387a184a1 box17503_7_gram624_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371 box17503_7_gram624_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x5198954354a15198954354a15198954354a15198954354a151986194 box17503_7_gram624_run16_eq (box17503_7_gram624_run24_eq)))

private def box17503_7_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram624_run24 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram624_left : Option (Grid 11) := box17503_7_gram624_leftRows.map Grid.ofRows
private theorem box17503_7_gram624_left_eq : splitChild? row17503Orientation.signs box17503_7_gram624_run24 0 0 1 8 (136258057965871) false = box17503_7_gram624_left := by decide +kernel

private def box17503_7_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram624_run24 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram624_right : Option (Grid 11) := box17503_7_gram624_rightRows.map Grid.ofRows
private theorem box17503_7_gram624_right_eq : splitChild? row17503Orientation.signs box17503_7_gram624_run24 0 0 1 8 (136258057965871) true = box17503_7_gram624_right := by decide +kernel

private def box17503_7_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram624_left.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a184a154a1a38193814381a08190818031))).map Grid.toRows)
private def box17503_7_gram625_run0 : Option (Grid 11) := box17503_7_gram625_run0Rows.map Grid.ofRows
private theorem box17503_7_gram625_run0_eq : (box17503_7_gram624_left.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a184a154a1a38193814381a08190818031)) = box17503_7_gram625_run0 := by decide +kernel

private def box17503_7_gram625_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram625_run0.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a1))).map Grid.toRows)
private def box17503_7_gram625_run8 : Option (Grid 11) := box17503_7_gram625_run8Rows.map Grid.ofRows
private theorem box17503_7_gram625_run8_eq : (box17503_7_gram625_run0.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a1)) = box17503_7_gram625_run8 := by decide +kernel

private def box17503_7_gram625_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram625_run8.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a8))).map Grid.toRows)
private def box17503_7_gram625_run16 : Option (Grid 11) := box17503_7_gram625_run16Rows.map Grid.ofRows
private theorem box17503_7_gram625_run16_eq : (box17503_7_gram625_run8.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a8)) = box17503_7_gram625_run16 := by decide +kernel

private def box17503_7_gram625_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram625_run16.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a18671657161205198))).map Grid.toRows)
private def box17503_7_gram625_run24 : Option (Grid 11) := box17503_7_gram625_run24Rows.map Grid.ofRows
private theorem box17503_7_gram625_run24_eq : (box17503_7_gram625_run16.bind (run row17503Orientation.signs 8 0x51202176619472516480215061205043605275a154a18671657161205198)) = box17503_7_gram625_run24 := by decide +kernel

private def box17503_7_gram625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram625_run24.bind (run row17503Orientation.signs 7 0x5120217661947251648021506120))).map Grid.toRows)
private def box17503_7_gram625_run32 : Option (Grid 11) := box17503_7_gram625_run32Rows.map Grid.ofRows
private theorem box17503_7_gram625_run32_eq : (box17503_7_gram625_run24.bind (run row17503Orientation.signs 7 0x5120217661947251648021506120)) = box17503_7_gram625_run32 := by decide +kernel

private theorem box17503_7_gram625_run : box17503_7_gram624_left.bind (run row17503Orientation.signs 39 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a184a154a1a38193814381a08190818031) = box17503_7_gram625_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a184a154a1a38193814381a08190818031 box17503_7_gram625_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a1 box17503_7_gram625_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a8 box17503_7_gram625_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x51202176619472516480215061205043605275a154a18671657161205198 box17503_7_gram625_run24_eq (box17503_7_gram625_run32_eq))))

def box17503_7_gram625 : Tree 11 := .close 39 0x51202176619472516480215061205043605275a154a1867165716120519895435043605275a154a14381408153a851a850a85198a09871839543504387a184a154a1a38193814381a08190818031
private theorem box17503_7_gram625_checked : box17503_7_gram625.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram624_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram625_run (by decide +kernel)

private def box17503_7_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram624_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031))).map Grid.toRows)
private def box17503_7_gram626_run0 : Option (Grid 11) := box17503_7_gram626_run0Rows.map Grid.ofRows
private theorem box17503_7_gram626_run0_eq : (box17503_7_gram624_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031)) = box17503_7_gram626_run0 := by decide +kernel

private def box17503_7_gram626_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram626_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a098718395435043))).map Grid.toRows)
private def box17503_7_gram626_run8 : Option (Grid 11) := box17503_7_gram626_run8Rows.map Grid.ofRows
private theorem box17503_7_gram626_run8_eq : (box17503_7_gram626_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a098718395435043)) = box17503_7_gram626_run8 := by decide +kernel

private def box17503_7_gram626_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram626_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a9412150))).map Grid.toRows)
private def box17503_7_gram626_run16 : Option (Grid 11) := box17503_7_gram626_run16Rows.map Grid.ofRows
private theorem box17503_7_gram626_run16_eq : (box17503_7_gram626_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a371a2517251a9412150)) = box17503_7_gram626_run16 := by decide +kernel

private def box17503_7_gram626_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram626_run16.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_7_gram626_run24 : Option (Grid 11) := box17503_7_gram626_run24Rows.map Grid.ofRows
private theorem box17503_7_gram626_run24_eq : (box17503_7_gram626_run16.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_7_gram626_run24 := by decide +kernel

private theorem box17503_7_gram626_run : box17503_7_gram624_right.bind (run row17503Orientation.signs 27 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031) = box17503_7_gram626_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031 box17503_7_gram626_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a098718395435043 box17503_7_gram626_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a9927697a19381a371a2517251a9412150 box17503_7_gram626_run16_eq (box17503_7_gram626_run24_eq)))

def box17503_7_gram626 : Tree 11 := .close 27 0x321032a921a9927697a19381a371a2517251a941215091a851a850a85198a09871839543504387a175a154a193814381a08190818031
private theorem box17503_7_gram626_checked : box17503_7_gram626.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram624_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram626_run (by decide +kernel)

def box17503_7_gram624 : Tree 11 := .split 30 0x5198954354a15198954354a15198954354a15198954354a151986194954353a864a774a154a193814381a371903175a891a851a87483718387a184a1 1 8 (136258057965871) box17503_7_gram625 box17503_7_gram626
private theorem box17503_7_gram624_checked : box17503_7_gram624.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram623_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram624_run box17503_7_gram624_left_eq box17503_7_gram624_right_eq box17503_7_gram625_checked box17503_7_gram626_checked

private def box17503_7_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram623_right.bind (run row17503Orientation.signs 7 0x504354a1903153a891a851a8a381))).map Grid.toRows)
private def box17503_7_gram627_run0 : Option (Grid 11) := box17503_7_gram627_run0Rows.map Grid.ofRows
private theorem box17503_7_gram627_run0_eq : (box17503_7_gram623_right.bind (run row17503Orientation.signs 7 0x504354a1903153a891a851a8a381)) = box17503_7_gram627_run0 := by decide +kernel

private theorem box17503_7_gram627_run : box17503_7_gram623_right.bind (run row17503Orientation.signs 7 0x504354a1903153a891a851a8a381) = box17503_7_gram627_run0 :=
  box17503_7_gram627_run0_eq

private def box17503_7_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram627_run0 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram627_left : Option (Grid 11) := box17503_7_gram627_leftRows.map Grid.ofRows
private theorem box17503_7_gram627_left_eq : splitChild? row17503Orientation.signs box17503_7_gram627_run0 0 0 1 8 (136258057965871) false = box17503_7_gram627_left := by decide +kernel

private def box17503_7_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram627_run0 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram627_right : Option (Grid 11) := box17503_7_gram627_rightRows.map Grid.ofRows
private theorem box17503_7_gram627_right_eq : splitChild? row17503Orientation.signs box17503_7_gram627_run0 0 0 1 8 (136258057965871) true = box17503_7_gram627_right := by decide +kernel

private def box17503_7_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram627_left.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a851a850a8a08384a1a381a08190818031))).map Grid.toRows)
private def box17503_7_gram628_run0 : Option (Grid 11) := box17503_7_gram628_run0Rows.map Grid.ofRows
private theorem box17503_7_gram628_run0_eq : (box17503_7_gram627_left.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a851a850a8a08384a1a381a08190818031)) = box17503_7_gram628_run0 := by decide +kernel

private def box17503_7_gram628_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram628_run0.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a8))).map Grid.toRows)
private def box17503_7_gram628_run8 : Option (Grid 11) := box17503_7_gram628_run8Rows.map Grid.ofRows
private theorem box17503_7_gram628_run8_eq : (box17503_7_gram628_run0.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a8)) = box17503_7_gram628_run8 := by decide +kernel

private def box17503_7_gram628_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram628_run8.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8))).map Grid.toRows)
private def box17503_7_gram628_run16 : Option (Grid 11) := box17503_7_gram628_run16Rows.map Grid.ofRows
private theorem box17503_7_gram628_run16_eq : (box17503_7_gram628_run8.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8)) = box17503_7_gram628_run16 := by decide +kernel

private def box17503_7_gram628_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram628_run16.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a285))).map Grid.toRows)
private def box17503_7_gram628_run24 : Option (Grid 11) := box17503_7_gram628_run24Rows.map Grid.ofRows
private theorem box17503_7_gram628_run24_eq : (box17503_7_gram628_run16.bind (run row17503Orientation.signs 8 0x321021766194645391a2659292a172a1638091802180612032a8a285)) = box17503_7_gram628_run24 := by decide +kernel

private def box17503_7_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram628_run24.bind (run row17503Orientation.signs 6 0x321021766194645391a26592))).map Grid.toRows)
private def box17503_7_gram628_run32 : Option (Grid 11) := box17503_7_gram628_run32Rows.map Grid.ofRows
private theorem box17503_7_gram628_run32_eq : (box17503_7_gram628_run24.bind (run row17503Orientation.signs 6 0x321021766194645391a26592)) = box17503_7_gram628_run32 := by decide +kernel

private theorem box17503_7_gram628_run : box17503_7_gram627_left.bind (run row17503Orientation.signs 38 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a851a850a8a08384a1a381a08190818031) = box17503_7_gram628_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a851a850a8a08384a1a381a08190818031 box17503_7_gram628_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a8 box17503_7_gram628_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8 box17503_7_gram628_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321021766194645391a2659292a172a1638091802180612032a8a285 box17503_7_gram628_run24_eq (box17503_7_gram628_run32_eq))))

def box17503_7_gram628 : Tree 11 := .close 38 0x321021766194645391a2659292a172a1638091802180612032a8a2859052605292a1a25182a02180215050a8954354a14381a081a251a980215053a851a850a8a08384a1a381a08190818031
private theorem box17503_7_gram628_checked : box17503_7_gram628.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram627_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram628_run (by decide +kernel)

private def box17503_7_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram627_right.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483718387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_7_gram629_run0 : Option (Grid 11) := box17503_7_gram629_run0Rows.map Grid.ofRows
private theorem box17503_7_gram629_run0_eq : (box17503_7_gram627_right.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483718387a184a1a381a081908140818031)) = box17503_7_gram629_run0 := by decide +kernel

private def box17503_7_gram629_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run0.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483))).map Grid.toRows)
private def box17503_7_gram629_run8 : Option (Grid 11) := box17503_7_gram629_run8Rows.map Grid.ofRows
private theorem box17503_7_gram629_run8_eq : (box17503_7_gram629_run0.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483)) = box17503_7_gram629_run8 := by decide +kernel

private def box17503_7_gram629_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run8.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a19381))).map Grid.toRows)
private def box17503_7_gram629_run16 : Option (Grid 11) := box17503_7_gram629_run16Rows.map Grid.ofRows
private theorem box17503_7_gram629_run16_eq : (box17503_7_gram629_run8.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a19381)) = box17503_7_gram629_run16 := by decide +kernel

private def box17503_7_gram629_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run16.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8))).map Grid.toRows)
private def box17503_7_gram629_run24 : Option (Grid 11) := box17503_7_gram629_run24Rows.map Grid.ofRows
private theorem box17503_7_gram629_run24_eq : (box17503_7_gram629_run16.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8)) = box17503_7_gram629_run24 := by decide +kernel

private def box17503_7_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run24.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251))).map Grid.toRows)
private def box17503_7_gram629_run32 : Option (Grid 11) := box17503_7_gram629_run32Rows.map Grid.ofRows
private theorem box17503_7_gram629_run32_eq : (box17503_7_gram629_run24.bind (run row17503Orientation.signs 8 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251)) = box17503_7_gram629_run32 := by decide +kernel

private def box17503_7_gram629_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run32.bind (run row17503Orientation.signs 8 0x32102176619432546152438165718490648091806120429692766194906260524081657172514251))).map Grid.toRows)
private def box17503_7_gram629_run40 : Option (Grid 11) := box17503_7_gram629_run40Rows.map Grid.ofRows
private theorem box17503_7_gram629_run40_eq : (box17503_7_gram629_run32.bind (run row17503Orientation.signs 8 0x32102176619432546152438165718490648091806120429692766194906260524081657172514251)) = box17503_7_gram629_run40 := by decide +kernel

private def box17503_7_gram629_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run40.bind (run row17503Orientation.signs 8 0x321021766194325461524381657184906480918061204296))).map Grid.toRows)
private def box17503_7_gram629_run48 : Option (Grid 11) := box17503_7_gram629_run48Rows.map Grid.ofRows
private theorem box17503_7_gram629_run48_eq : (box17503_7_gram629_run40.bind (run row17503Orientation.signs 8 0x321021766194325461524381657184906480918061204296)) = box17503_7_gram629_run48 := by decide +kernel

private def box17503_7_gram629_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram629_run48.bind (run row17503Orientation.signs 4 0x3210217661943254))).map Grid.toRows)
private def box17503_7_gram629_run56 : Option (Grid 11) := box17503_7_gram629_run56Rows.map Grid.ofRows
private theorem box17503_7_gram629_run56_eq : (box17503_7_gram629_run48.bind (run row17503Orientation.signs 4 0x3210217661943254)) = box17503_7_gram629_run56 := by decide +kernel

private theorem box17503_7_gram629_run : box17503_7_gram627_right.bind (run row17503Orientation.signs 60 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483718387a184a1a381a081908140818031) = box17503_7_gram629_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483718387a184a1a381a081908140818031 box17503_7_gram629_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483 box17503_7_gram629_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a19381 box17503_7_gram629_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8 box17503_7_gram629_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251 box17503_7_gram629_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x32102176619432546152438165718490648091806120429692766194906260524081657172514251 box17503_7_gram629_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x321021766194325461524381657184906480918061204296 box17503_7_gram629_run48_eq (box17503_7_gram629_run56_eq)))))))

def box17503_7_gram629 : Tree 11 := .close 60 0x3210217661943254615243816571849064809180612042969276619490626052408165717251425164809276605275a154a192a16571a251725151986194954375a154a1612050a8519864a79543605297a174a154a193814381a941a03153a891a851a850a87483718387a184a1a381a081908140818031
private theorem box17503_7_gram629_checked : box17503_7_gram629.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram627_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram629_run (by decide +kernel)

def box17503_7_gram627 : Tree 11 := .split 7 0x504354a1903153a891a851a8a381 1 8 (136258057965871) box17503_7_gram628 box17503_7_gram629
private theorem box17503_7_gram627_checked : box17503_7_gram627.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram623_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram627_run box17503_7_gram627_left_eq box17503_7_gram627_right_eq box17503_7_gram628_checked box17503_7_gram629_checked

def box17503_7_gram623 : Tree 11 := .split 3 0x438184a140a1 8 10 (-134299832650934) box17503_7_gram624 box17503_7_gram627
private theorem box17503_7_gram623_checked : box17503_7_gram623.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram622_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram623_run box17503_7_gram623_left_eq box17503_7_gram623_right_eq box17503_7_gram624_checked box17503_7_gram627_checked

private def box17503_7_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram622_right.bind (run row17503Orientation.signs 8 0x519895a353a893814381a371a94175a891a891a4718387a184a1))).map Grid.toRows)
private def box17503_7_gram630_run0 : Option (Grid 11) := box17503_7_gram630_run0Rows.map Grid.ofRows
private theorem box17503_7_gram630_run0_eq : (box17503_7_gram622_right.bind (run row17503Orientation.signs 8 0x519895a353a893814381a371a94175a891a891a4718387a184a1)) = box17503_7_gram630_run0 := by decide +kernel

private def box17503_7_gram630_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram630_run0.bind (run row17503Orientation.signs 5 0x519895a353a893814381))).map Grid.toRows)
private def box17503_7_gram630_run8 : Option (Grid 11) := box17503_7_gram630_run8Rows.map Grid.ofRows
private theorem box17503_7_gram630_run8_eq : (box17503_7_gram630_run0.bind (run row17503Orientation.signs 5 0x519895a353a893814381)) = box17503_7_gram630_run8 := by decide +kernel

private theorem box17503_7_gram630_run : box17503_7_gram622_right.bind (run row17503Orientation.signs 13 0x519895a353a893814381a371a94175a891a891a4718387a184a1) = box17503_7_gram630_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x519895a353a893814381a371a94175a891a891a4718387a184a1 box17503_7_gram630_run0_eq (box17503_7_gram630_run8_eq)

private def box17503_7_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram630_run8 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram630_left : Option (Grid 11) := box17503_7_gram630_leftRows.map Grid.ofRows
private theorem box17503_7_gram630_left_eq : splitChild? row17503Orientation.signs box17503_7_gram630_run8 0 0 8 10 (-134299832650934) false = box17503_7_gram630_left := by decide +kernel

private def box17503_7_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram630_run8 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram630_right : Option (Grid 11) := box17503_7_gram630_rightRows.map Grid.ofRows
private theorem box17503_7_gram630_right_eq : splitChild? row17503Orientation.signs box17503_7_gram630_run8 0 0 8 10 (-134299832650934) true = box17503_7_gram630_right := by decide +kernel

private def box17503_7_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram630_left.bind (run row17503Orientation.signs 8 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a991a851a85198a28595a3718387a1a981))).map Grid.toRows)
private def box17503_7_gram631_run0 : Option (Grid 11) := box17503_7_gram631_run0Rows.map Grid.ofRows
private theorem box17503_7_gram631_run0_eq : (box17503_7_gram630_left.bind (run row17503Orientation.signs 8 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a991a851a85198a28595a3718387a1a981)) = box17503_7_gram631_run0 := by decide +kernel

private def box17503_7_gram631_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram631_run0.bind (run row17503Orientation.signs 8 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a9))).map Grid.toRows)
private def box17503_7_gram631_run8 : Option (Grid 11) := box17503_7_gram631_run8Rows.map Grid.ofRows
private theorem box17503_7_gram631_run8_eq : (box17503_7_gram631_run0.bind (run row17503Orientation.signs 8 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a9)) = box17503_7_gram631_run8 := by decide +kernel

private def box17503_7_gram631_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram631_run8.bind (run row17503Orientation.signs 8 0x726172512130321032a921a99276619461526571725164a961a95198))).map Grid.toRows)
private def box17503_7_gram631_run16 : Option (Grid 11) := box17503_7_gram631_run16Rows.map Grid.ofRows
private theorem box17503_7_gram631_run16_eq : (box17503_7_gram631_run8.bind (run row17503Orientation.signs 8 0x726172512130321032a921a99276619461526571725164a961a95198)) = box17503_7_gram631_run16 := by decide +kernel

private def box17503_7_gram631_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram631_run16.bind (run row17503Orientation.signs 6 0x726172512130321032a921a9))).map Grid.toRows)
private def box17503_7_gram631_run24 : Option (Grid 11) := box17503_7_gram631_run24Rows.map Grid.ofRows
private theorem box17503_7_gram631_run24_eq : (box17503_7_gram631_run16.bind (run row17503Orientation.signs 6 0x726172512130321032a921a9)) = box17503_7_gram631_run24 := by decide +kernel

private theorem box17503_7_gram631_run : box17503_7_gram630_left.bind (run row17503Orientation.signs 30 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a991a851a85198a28595a3718387a1a981) = box17503_7_gram631_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a991a851a85198a28595a3718387a1a981 box17503_7_gram631_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a9 box17503_7_gram631_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x726172512130321032a921a99276619461526571725164a961a95198 box17503_7_gram631_run16_eq (box17503_7_gram631_run24_eq)))

def box17503_7_gram631 : Tree 11 := .close 30 0x726172512130321032a921a99276619461526571725164a961a95198619495a397a175a19381a371a94164a991a851a85198a28595a3718387a1a981
private theorem box17503_7_gram631_checked : box17503_7_gram631.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram630_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram631_run (by decide +kernel)

private def box17503_7_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram630_right.bind (run row17503Orientation.signs 8 0x75a195a85198954354a1a94153a891a851a8))).map Grid.toRows)
private def box17503_7_gram632_run0 : Option (Grid 11) := box17503_7_gram632_run0Rows.map Grid.ofRows
private theorem box17503_7_gram632_run0_eq : (box17503_7_gram630_right.bind (run row17503Orientation.signs 8 0x75a195a85198954354a1a94153a891a851a8)) = box17503_7_gram632_run0 := by decide +kernel

private def box17503_7_gram632_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram632_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_7_gram632_run8 : Option (Grid 11) := box17503_7_gram632_run8Rows.map Grid.ofRows
private theorem box17503_7_gram632_run8_eq : (box17503_7_gram632_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_7_gram632_run8 := by decide +kernel

private theorem box17503_7_gram632_run : box17503_7_gram630_right.bind (run row17503Orientation.signs 9 0x75a195a85198954354a1a94153a891a851a8) = box17503_7_gram632_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a195a85198954354a1a94153a891a851a8 box17503_7_gram632_run0_eq (box17503_7_gram632_run8_eq)

private def box17503_7_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram632_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram632_left : Option (Grid 11) := box17503_7_gram632_leftRows.map Grid.ofRows
private theorem box17503_7_gram632_left_eq : splitChild? row17503Orientation.signs box17503_7_gram632_run8 0 0 1 8 (136258057965871) false = box17503_7_gram632_left := by decide +kernel

private def box17503_7_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram632_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram632_right : Option (Grid 11) := box17503_7_gram632_rightRows.map Grid.ofRows
private theorem box17503_7_gram632_right_eq : splitChild? row17503Orientation.signs box17503_7_gram632_run8 0 0 1 8 (136258057965871) true = box17503_7_gram632_right := by decide +kernel

private def box17503_7_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram632_left.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a14381408153a85198718387a184a1a38193818031))).map Grid.toRows)
private def box17503_7_gram633_run0 : Option (Grid 11) := box17503_7_gram633_run0Rows.map Grid.ofRows
private theorem box17503_7_gram633_run0_eq : (box17503_7_gram632_left.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a14381408153a85198718387a184a1a38193818031)) = box17503_7_gram633_run0 := by decide +kernel

private def box17503_7_gram633_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram633_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a143814081))).map Grid.toRows)
private def box17503_7_gram633_run8 : Option (Grid 11) := box17503_7_gram633_run8Rows.map Grid.ofRows
private theorem box17503_7_gram633_run8_eq : (box17503_7_gram633_run0.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a143814081)) = box17503_7_gram633_run8 := by decide +kernel

private def box17503_7_gram633_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram633_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253321021a9927692a1a25172512150))).map Grid.toRows)
private def box17503_7_gram633_run16 : Option (Grid 11) := box17503_7_gram633_run16Rows.map Grid.ofRows
private theorem box17503_7_gram633_run16_eq : (box17503_7_gram633_run8.bind (run row17503Orientation.signs 8 0x321032a8219882a582a3a293a253321021a9927692a1a25172512150)) = box17503_7_gram633_run16 := by decide +kernel

private def box17503_7_gram633_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram633_run16.bind (run row17503Orientation.signs 6 0x321032a8219882a582a3a293))).map Grid.toRows)
private def box17503_7_gram633_run24 : Option (Grid 11) := box17503_7_gram633_run24Rows.map Grid.ofRows
private theorem box17503_7_gram633_run24_eq : (box17503_7_gram633_run16.bind (run row17503Orientation.signs 6 0x321032a8219882a582a3a293)) = box17503_7_gram633_run24 := by decide +kernel

private theorem box17503_7_gram633_run : box17503_7_gram632_left.bind (run row17503Orientation.signs 30 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a14381408153a85198718387a184a1a38193818031) = box17503_7_gram633_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a14381408153a85198718387a184a1a38193818031 box17503_7_gram633_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a143814081 box17503_7_gram633_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a8219882a582a3a293a253321021a9927692a1a25172512150 box17503_7_gram633_run16_eq (box17503_7_gram633_run24_eq)))

def box17503_7_gram633 : Tree 11 := .close 30 0x321032a8219882a582a3a293a253321021a9927692a1a2517251215051989543504397a175a154a14381408153a85198718387a184a1a38193818031
private theorem box17503_7_gram633_checked : box17503_7_gram633.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram632_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram633_run (by decide +kernel)

private def box17503_7_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram632_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a851987183504387a14381a0818031))).map Grid.toRows)
private def box17503_7_gram634_run0 : Option (Grid 11) := box17503_7_gram634_run0Rows.map Grid.ofRows
private theorem box17503_7_gram634_run0_eq : (box17503_7_gram632_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a850a851987183504387a14381a0818031)) = box17503_7_gram634_run0 := by decide +kernel

private def box17503_7_gram634_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram634_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a8))).map Grid.toRows)
private def box17503_7_gram634_run8 : Option (Grid 11) := box17503_7_gram634_run8Rows.map Grid.ofRows
private theorem box17503_7_gram634_run8_eq : (box17503_7_gram634_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a19381a2517251a941215091a851a8)) = box17503_7_gram634_run8 := by decide +kernel

private def box17503_7_gram634_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram634_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276))).map Grid.toRows)
private def box17503_7_gram634_run16 : Option (Grid 11) := box17503_7_gram634_run16Rows.map Grid.ofRows
private theorem box17503_7_gram634_run16_eq : (box17503_7_gram634_run8.bind (run row17503Orientation.signs 4 0x321032a921a99276)) = box17503_7_gram634_run16 := by decide +kernel

private theorem box17503_7_gram634_run : box17503_7_gram632_right.bind (run row17503Orientation.signs 20 0x321032a921a9927697a19381a2517251a941215091a851a850a851987183504387a14381a0818031) = box17503_7_gram634_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9927697a19381a2517251a941215091a851a850a851987183504387a14381a0818031 box17503_7_gram634_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9927697a19381a2517251a941215091a851a8 box17503_7_gram634_run8_eq (box17503_7_gram634_run16_eq))

def box17503_7_gram634 : Tree 11 := .close 20 0x321032a921a9927697a19381a2517251a941215091a851a850a851987183504387a14381a0818031
private theorem box17503_7_gram634_checked : box17503_7_gram634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram632_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram634_run (by decide +kernel)

def box17503_7_gram632 : Tree 11 := .split 9 0x75a195a85198954354a1a94153a891a851a8 1 8 (136258057965871) box17503_7_gram633 box17503_7_gram634
private theorem box17503_7_gram632_checked : box17503_7_gram632.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram630_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram632_run box17503_7_gram632_left_eq box17503_7_gram632_right_eq box17503_7_gram633_checked box17503_7_gram634_checked

def box17503_7_gram630 : Tree 11 := .split 13 0x519895a353a893814381a371a94175a891a891a4718387a184a1 8 10 (-134299832650934) box17503_7_gram631 box17503_7_gram632
private theorem box17503_7_gram630_checked : box17503_7_gram630.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram622_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram630_run box17503_7_gram630_left_eq box17503_7_gram630_right_eq box17503_7_gram631_checked box17503_7_gram632_checked

def box17503_7_gram622 : Tree 11 := .split 2 0x9381a081 1 10 (134299832650932) box17503_7_gram623 box17503_7_gram630
private theorem box17503_7_gram622_checked : box17503_7_gram622.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram606_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram622_run box17503_7_gram622_left_eq box17503_7_gram622_right_eq box17503_7_gram623_checked box17503_7_gram630_checked

def box17503_7_gram606 : Tree 11 := .split 2 0x82a584a1 1 8 (123978338667382) box17503_7_gram607 box17503_7_gram622
theorem box17503_7_gram606_checked : box17503_7_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram605_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram606_run box17503_7_gram606_left_eq box17503_7_gram606_right_eq box17503_7_gram607_checked box17503_7_gram622_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
