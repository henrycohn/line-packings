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
private def box17503_11_gram1604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1584_right.bind (run row17503Orientation.signs 5 0x9183938191a451a49183))).map Grid.toRows)
private def box17503_11_gram1604_run0 : Option (Grid 11) := box17503_11_gram1604_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1604_run0_eq : (box17503_11_gram1584_right.bind (run row17503Orientation.signs 5 0x9183938191a451a49183)) = box17503_11_gram1604_run0 := by decide +kernel

private theorem box17503_11_gram1604_run : box17503_11_gram1584_right.bind (run row17503Orientation.signs 5 0x9183938191a451a49183) = box17503_11_gram1604_run0 :=
  box17503_11_gram1604_run0_eq

private def box17503_11_gram1604_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1604_run0 0 0 8 10 (-37184014893588) false).map Grid.toRows)
private def box17503_11_gram1604_left : Option (Grid 11) := box17503_11_gram1604_leftRows.map Grid.ofRows
private theorem box17503_11_gram1604_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1604_run0 0 0 8 10 (-37184014893588) false = box17503_11_gram1604_left := by decide +kernel

private def box17503_11_gram1604_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1604_run0 0 0 8 10 (-37184014893588) true).map Grid.toRows)
private def box17503_11_gram1604_right : Option (Grid 11) := box17503_11_gram1604_rightRows.map Grid.ofRows
private theorem box17503_11_gram1604_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1604_run0 0 0 8 10 (-37184014893588) true = box17503_11_gram1604_right := by decide +kernel

private def box17503_11_gram1605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1604_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_11_gram1605_run0 : Option (Grid 11) := box17503_11_gram1605_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1605_run0_eq : (box17503_11_gram1604_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_11_gram1605_run0 := by decide +kernel

private theorem box17503_11_gram1605_run : box17503_11_gram1604_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_11_gram1605_run0 :=
  box17503_11_gram1605_run0_eq

private def box17503_11_gram1605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1605_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1605_left : Option (Grid 11) := box17503_11_gram1605_leftRows.map Grid.ofRows
private theorem box17503_11_gram1605_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1605_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1605_left := by decide +kernel

private def box17503_11_gram1605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1605_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1605_right : Option (Grid 11) := box17503_11_gram1605_rightRows.map Grid.ofRows
private theorem box17503_11_gram1605_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1605_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1605_right := by decide +kernel

private def box17503_11_gram1606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1605_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a14381a25193a853a851a884a150a1a381a08190318031))).map Grid.toRows)
private def box17503_11_gram1606_run0 : Option (Grid 11) := box17503_11_gram1606_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1606_run0_eq : (box17503_11_gram1605_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a14381a25193a853a851a884a150a1a381a08190318031)) = box17503_11_gram1606_run0 := by decide +kernel

private def box17503_11_gram1606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1606_run0.bind (run row17503Orientation.signs 7 0x93a8a943954354a14381a25193a8))).map Grid.toRows)
private def box17503_11_gram1606_run8 : Option (Grid 11) := box17503_11_gram1606_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1606_run8_eq : (box17503_11_gram1606_run0.bind (run row17503Orientation.signs 7 0x93a8a943954354a14381a25193a8)) = box17503_11_gram1606_run8 := by decide +kernel

private theorem box17503_11_gram1606_run : box17503_11_gram1605_left.bind (run row17503Orientation.signs 15 0x93a8a943954354a14381a25193a853a851a884a150a1a381a08190318031) = box17503_11_gram1606_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a943954354a14381a25193a853a851a884a150a1a381a08190318031 box17503_11_gram1606_run0_eq (box17503_11_gram1606_run8_eq)

private def box17503_11_gram1606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1606_run8 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1606_left : Option (Grid 11) := box17503_11_gram1606_leftRows.map Grid.ofRows
private theorem box17503_11_gram1606_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1606_run8 0 0 1 10 (143232695550819) false = box17503_11_gram1606_left := by decide +kernel

private def box17503_11_gram1606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1606_run8 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1606_right : Option (Grid 11) := box17503_11_gram1606_rightRows.map Grid.ofRows
private theorem box17503_11_gram1606_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1606_run8 0 0 1 10 (143232695550819) true = box17503_11_gram1606_right := by decide +kernel

private def box17503_11_gram1607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1606_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1607_run0 : Option (Grid 11) := box17503_11_gram1607_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1607_run0_eq : (box17503_11_gram1606_left.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a851a850a8a94384a140a1a381a081a251)) = box17503_11_gram1607_run0 := by decide +kernel

private def box17503_11_gram1607_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1607_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a8))).map Grid.toRows)
private def box17503_11_gram1607_run8 : Option (Grid 11) := box17503_11_gram1607_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1607_run8_eq : (box17503_11_gram1607_run0.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a8)) = box17503_11_gram1607_run8 := by decide +kernel

private def box17503_11_gram1607_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1607_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989285905282a095a8))).map Grid.toRows)
private def box17503_11_gram1607_run16 : Option (Grid 11) := box17503_11_gram1607_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1607_run16_eq : (box17503_11_gram1607_run8.bind (run row17503Orientation.signs 8 0x40988094905250a140a1a041849040989285905282a095a8)) = box17503_11_gram1607_run16 := by decide +kernel

private def box17503_11_gram1607_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1607_run16.bind (run row17503Orientation.signs 4 0x40988094905250a1))).map Grid.toRows)
private def box17503_11_gram1607_run24 : Option (Grid 11) := box17503_11_gram1607_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1607_run24_eq : (box17503_11_gram1607_run16.bind (run row17503Orientation.signs 4 0x40988094905250a1)) = box17503_11_gram1607_run24 := by decide +kernel

private theorem box17503_11_gram1607_run : box17503_11_gram1606_left.bind (run row17503Orientation.signs 28 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a851a850a8a94384a140a1a381a081a251) = box17503_11_gram1607_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a851a850a8a94384a140a1a381a081a251 box17503_11_gram1607_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a8 box17503_11_gram1607_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x40988094905250a140a1a041849040989285905282a095a8 box17503_11_gram1607_run16_eq (box17503_11_gram1607_run24_eq)))

def box17503_11_gram1607 : Tree 11 := .close 28 0x40988094905250a140a1a041849040989285905282a095a89285a9434381a25182a0215095a893a851a850a8a94384a140a1a381a081a251
private theorem box17503_11_gram1607_checked : box17503_11_gram1607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1606_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1607_run (by decide +kernel)

private def box17503_11_gram1608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1606_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1608_run0 : Option (Grid 11) := box17503_11_gram1608_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run0_eq : (box17503_11_gram1606_right.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081)) = box17503_11_gram1608_run0 := by decide +kernel

private def box17503_11_gram1608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1608_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_11_gram1608_run8 : Option (Grid 11) := box17503_11_gram1608_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run8_eq : (box17503_11_gram1608_run0.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a8)) = box17503_11_gram1608_run8 := by decide +kernel

private def box17503_11_gram1608_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1608_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a9435043))).map Grid.toRows)
private def box17503_11_gram1608_run16 : Option (Grid 11) := box17503_11_gram1608_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run16_eq : (box17503_11_gram1608_run8.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a9435043)) = box17503_11_gram1608_run16 := by decide +kernel

private def box17503_11_gram1608_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1608_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a285))).map Grid.toRows)
private def box17503_11_gram1608_run24 : Option (Grid 11) := box17503_11_gram1608_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run24_eq : (box17503_11_gram1608_run16.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a285)) = box17503_11_gram1608_run24 := by decide +kernel

private def box17503_11_gram1608_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1608_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a9439052))).map Grid.toRows)
private def box17503_11_gram1608_run32 : Option (Grid 11) := box17503_11_gram1608_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run32_eq : (box17503_11_gram1608_run24.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a9439052)) = box17503_11_gram1608_run32 := by decide +kernel

private def box17503_11_gram1608_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1608_run32.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8))).map Grid.toRows)
private def box17503_11_gram1608_run40 : Option (Grid 11) := box17503_11_gram1608_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run40_eq : (box17503_11_gram1608_run32.bind (run row17503Orientation.signs 8 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8)) = box17503_11_gram1608_run40 := by decide +kernel

private def box17503_11_gram1608_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1608_run40.bind (run row17503Orientation.signs 5 0x1053509292a190a150a1))).map Grid.toRows)
private def box17503_11_gram1608_run48 : Option (Grid 11) := box17503_11_gram1608_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1608_run48_eq : (box17503_11_gram1608_run40.bind (run row17503Orientation.signs 5 0x1053509292a190a150a1)) = box17503_11_gram1608_run48 := by decide +kernel

private theorem box17503_11_gram1608_run : box17503_11_gram1606_right.bind (run row17503Orientation.signs 53 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081) = box17503_11_gram1608_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081 box17503_11_gram1608_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a8 box17503_11_gram1608_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a9435043 box17503_11_gram1608_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a285 box17503_11_gram1608_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a9439052 box17503_11_gram1608_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8 box17503_11_gram1608_run40_eq (box17503_11_gram1608_run48_eq))))))

def box17503_11_gram1608 : Tree 11 := .close 53 0x1053509292a190a150a1a251a941a04121a0a9809140913090a8a298a09840988295a2859184a943905250a140a14381a04182a084904098a2859285905282a095a893a89285a943504354a14381a25182a0215095a893a853a851a850a851a4a94384a140a1a381a081
private theorem box17503_11_gram1608_checked : box17503_11_gram1608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1606_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1608_run (by decide +kernel)

def box17503_11_gram1606 : Tree 11 := .split 15 0x93a8a943954354a14381a25193a853a851a884a150a1a381a08190318031 1 10 (143232695550819) box17503_11_gram1607 box17503_11_gram1608
private theorem box17503_11_gram1606_checked : box17503_11_gram1606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1605_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1606_run box17503_11_gram1606_left_eq box17503_11_gram1606_right_eq box17503_11_gram1607_checked box17503_11_gram1608_checked

private def box17503_11_gram1609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1605_right.bind (run row17503Orientation.signs 8 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a853a851a850a884a1a381a08150818031))).map Grid.toRows)
private def box17503_11_gram1609_run0 : Option (Grid 11) := box17503_11_gram1609_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1609_run0_eq : (box17503_11_gram1605_right.bind (run row17503Orientation.signs 8 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a853a851a850a884a1a381a08150818031)) = box17503_11_gram1609_run0 := by decide +kernel

private def box17503_11_gram1609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1609_run0.bind (run row17503Orientation.signs 8 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a8))).map Grid.toRows)
private def box17503_11_gram1609_run8 : Option (Grid 11) := box17503_11_gram1609_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1609_run8_eq : (box17503_11_gram1609_run0.bind (run row17503Orientation.signs 8 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a8)) = box17503_11_gram1609_run8 := by decide +kernel

private def box17503_11_gram1609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1609_run8.bind (run row17503Orientation.signs 8 0xa28582959285903195a893a8a94393a82150))).map Grid.toRows)
private def box17503_11_gram1609_run16 : Option (Grid 11) := box17503_11_gram1609_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1609_run16_eq : (box17503_11_gram1609_run8.bind (run row17503Orientation.signs 8 0xa28582959285903195a893a8a94393a82150)) = box17503_11_gram1609_run16 := by decide +kernel

private def box17503_11_gram1609_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1609_run16.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_11_gram1609_run24 : Option (Grid 11) := box17503_11_gram1609_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1609_run24_eq : (box17503_11_gram1609_run16.bind (run row17503Orientation.signs 1 0xa285)) = box17503_11_gram1609_run24 := by decide +kernel

private theorem box17503_11_gram1609_run : box17503_11_gram1605_right.bind (run row17503Orientation.signs 25 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a853a851a850a884a1a381a08150818031) = box17503_11_gram1609_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a853a851a850a884a1a381a08150818031 box17503_11_gram1609_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a8 box17503_11_gram1609_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582959285903195a893a8a94393a82150 box17503_11_gram1609_run16_eq (box17503_11_gram1609_run24_eq)))

private def box17503_11_gram1609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1609_run24 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1609_left : Option (Grid 11) := box17503_11_gram1609_leftRows.map Grid.ofRows
private theorem box17503_11_gram1609_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1609_run24 0 0 1 10 (143232695550819) false = box17503_11_gram1609_left := by decide +kernel

private def box17503_11_gram1609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1609_run24 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1609_right : Option (Grid 11) := box17503_11_gram1609_rightRows.map Grid.ofRows
private theorem box17503_11_gram1609_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1609_run24 0 0 1 10 (143232695550819) true = box17503_11_gram1609_right := by decide +kernel

private def box17503_11_gram1610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1609_left.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1610_run0 : Option (Grid 11) := box17503_11_gram1610_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run0_eq : (box17503_11_gram1609_left.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a851a850a8a94384a140a1a381a081a251)) = box17503_11_gram1610_run0 := by decide +kernel

private def box17503_11_gram1610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run0.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a8))).map Grid.toRows)
private def box17503_11_gram1610_run8 : Option (Grid 11) := box17503_11_gram1610_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run8_eq : (box17503_11_gram1610_run0.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a8)) = box17503_11_gram1610_run8 := by decide +kernel

private def box17503_11_gram1610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run8.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a943))).map Grid.toRows)
private def box17503_11_gram1610_run16 : Option (Grid 11) := box17503_11_gram1610_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run16_eq : (box17503_11_gram1610_run8.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a943)) = box17503_11_gram1610_run16 := by decide +kernel

private def box17503_11_gram1610_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run16.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052))).map Grid.toRows)
private def box17503_11_gram1610_run24 : Option (Grid 11) := box17503_11_gram1610_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run24_eq : (box17503_11_gram1610_run16.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052)) = box17503_11_gram1610_run24 := by decide +kernel

private def box17503_11_gram1610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run24.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a8))).map Grid.toRows)
private def box17503_11_gram1610_run32 : Option (Grid 11) := box17503_11_gram1610_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run32_eq : (box17503_11_gram1610_run24.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a8)) = box17503_11_gram1610_run32 := by decide +kernel

private def box17503_11_gram1610_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run32.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285))).map Grid.toRows)
private def box17503_11_gram1610_run40 : Option (Grid 11) := box17503_11_gram1610_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run40_eq : (box17503_11_gram1610_run32.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285)) = box17503_11_gram1610_run40 := by decide +kernel

private def box17503_11_gram1610_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run40.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0))).map Grid.toRows)
private def box17503_11_gram1610_run48 : Option (Grid 11) := box17503_11_gram1610_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run48_eq : (box17503_11_gram1610_run40.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0)) = box17503_11_gram1610_run48 := by decide +kernel

private def box17503_11_gram1610_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run48.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285))).map Grid.toRows)
private def box17503_11_gram1610_run56 : Option (Grid 11) := box17503_11_gram1610_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run56_eq : (box17503_11_gram1610_run48.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285)) = box17503_11_gram1610_run56 := by decide +kernel

private def box17503_11_gram1610_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run56.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0))).map Grid.toRows)
private def box17503_11_gram1610_run64 : Option (Grid 11) := box17503_11_gram1610_run64Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run64_eq : (box17503_11_gram1610_run56.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0)) = box17503_11_gram1610_run64 := by decide +kernel

private def box17503_11_gram1610_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run64.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943))).map Grid.toRows)
private def box17503_11_gram1610_run72 : Option (Grid 11) := box17503_11_gram1610_run72Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run72_eq : (box17503_11_gram1610_run64.bind (run row17503Orientation.signs 8 0x843084204310421082a921a991a8a298409882a5a943)) = box17503_11_gram1610_run72 := by decide +kernel

private def box17503_11_gram1610_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1610_run72.bind (run row17503Orientation.signs 3 0x843084204310))).map Grid.toRows)
private def box17503_11_gram1610_run80 : Option (Grid 11) := box17503_11_gram1610_run80Rows.map Grid.ofRows
private theorem box17503_11_gram1610_run80_eq : (box17503_11_gram1610_run72.bind (run row17503Orientation.signs 3 0x843084204310)) = box17503_11_gram1610_run80 := by decide +kernel

private theorem box17503_11_gram1610_run : box17503_11_gram1609_left.bind (run row17503Orientation.signs 83 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a851a850a8a94384a140a1a381a081a251) = box17503_11_gram1610_run80 :=
  run_from_eq row17503Orientation.signs 8 75 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a851a850a8a94384a140a1a381a081a251 box17503_11_gram1610_run0_eq (run_from_eq row17503Orientation.signs 8 67 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a8 box17503_11_gram1610_run8_eq (run_from_eq row17503Orientation.signs 8 59 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a943 box17503_11_gram1610_run16_eq (run_from_eq row17503Orientation.signs 8 51 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052 box17503_11_gram1610_run24_eq (run_from_eq row17503Orientation.signs 8 43 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a8 box17503_11_gram1610_run32_eq (run_from_eq row17503Orientation.signs 8 35 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285 box17503_11_gram1610_run40_eq (run_from_eq row17503Orientation.signs 8 27 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0 box17503_11_gram1610_run48_eq (run_from_eq row17503Orientation.signs 8 19 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285 box17503_11_gram1610_run56_eq (run_from_eq row17503Orientation.signs 8 11 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0 box17503_11_gram1610_run64_eq (run_from_eq row17503Orientation.signs 8 3 0x843084204310421082a921a991a8a298409882a5a943 box17503_11_gram1610_run72_eq (box17503_11_gram1610_run80_eq))))))))))

def box17503_11_gram1610 : Tree 11 := .close 83 0x843084204310421082a921a991a8a298409882a5a943905292a150a14381a2514251a04121a0849091809130a31095a893a84098a285a9439043504390524381a251a04121a0849095a893a8509840988295a2859285a94390524381a251a04121a0849095a85098409882a58295a2859285a9439052a25121a095a893a892a882a58295a94354a14381a251503121a095a893a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_11_gram1610_checked : box17503_11_gram1610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1609_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1610_run (by decide +kernel)

private def box17503_11_gram1611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1609_right.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a891a451a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1611_run0 : Option (Grid 11) := box17503_11_gram1611_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run0_eq : (box17503_11_gram1609_right.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a891a451a4a94384a154a140a1a381a081)) = box17503_11_gram1611_run0 := by decide +kernel

private def box17503_11_gram1611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run0.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a8))).map Grid.toRows)
private def box17503_11_gram1611_run8 : Option (Grid 11) := box17503_11_gram1611_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run8_eq : (box17503_11_gram1611_run0.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a8)) = box17503_11_gram1611_run8 := by decide +kernel

private def box17503_11_gram1611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run8.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381))).map Grid.toRows)
private def box17503_11_gram1611_run16 : Option (Grid 11) := box17503_11_gram1611_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run16_eq : (box17503_11_gram1611_run8.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381)) = box17503_11_gram1611_run16 := by decide +kernel

private def box17503_11_gram1611_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run16.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5))).map Grid.toRows)
private def box17503_11_gram1611_run24 : Option (Grid 11) := box17503_11_gram1611_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run24_eq : (box17503_11_gram1611_run16.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5)) = box17503_11_gram1611_run24 := by decide +kernel

private def box17503_11_gram1611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run24.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052))).map Grid.toRows)
private def box17503_11_gram1611_run32 : Option (Grid 11) := box17503_11_gram1611_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run32_eq : (box17503_11_gram1611_run24.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052)) = box17503_11_gram1611_run32 := by decide +kernel

private def box17503_11_gram1611_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run32.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a9419180))).map Grid.toRows)
private def box17503_11_gram1611_run40 : Option (Grid 11) := box17503_11_gram1611_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run40_eq : (box17503_11_gram1611_run32.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a9419180)) = box17503_11_gram1611_run40 := by decide +kernel

private def box17503_11_gram1611_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run40.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8))).map Grid.toRows)
private def box17503_11_gram1611_run48 : Option (Grid 11) := box17503_11_gram1611_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run48_eq : (box17503_11_gram1611_run40.bind (run row17503Orientation.signs 8 0x1093905292a1a94150415021a28091802130321082a932a993a892a8)) = box17503_11_gram1611_run48 := by decide +kernel

private def box17503_11_gram1611_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1611_run48.bind (run row17503Orientation.signs 6 0x1093905292a1a94150415021))).map Grid.toRows)
private def box17503_11_gram1611_run56 : Option (Grid 11) := box17503_11_gram1611_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1611_run56_eq : (box17503_11_gram1611_run48.bind (run row17503Orientation.signs 6 0x1093905292a1a94150415021)) = box17503_11_gram1611_run56 := by decide +kernel

private theorem box17503_11_gram1611_run : box17503_11_gram1609_right.bind (run row17503Orientation.signs 62 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a891a451a4a94384a154a140a1a381a081) = box17503_11_gram1611_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a891a451a4a94384a154a140a1a381a081 box17503_11_gram1611_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a8 box17503_11_gram1611_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381 box17503_11_gram1611_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5 box17503_11_gram1611_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052 box17503_11_gram1611_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a9419180 box17503_11_gram1611_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x1093905292a1a94150415021a28091802130321082a932a993a892a8 box17503_11_gram1611_run48_eq (box17503_11_gram1611_run56_eq)))))))

def box17503_11_gram1611 : Tree 11 := .close 62 0x1093905292a1a94150415021a28091802130321082a932a993a892a8a298409882a591a49052a251a94191802150913095a892a85098a94390439052a2515031215095a893a892a8509882a5829591a451a4a943905254a192a14381a2515031215095a893a891a851a850a891a451a4a94384a154a140a1a381a081
private theorem box17503_11_gram1611_checked : box17503_11_gram1611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1609_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1611_run (by decide +kernel)

def box17503_11_gram1609 : Tree 11 := .split 25 0xa28582959285903195a893a8a94393a8215082a5a943954354a14381a251503193a853a851a850a884a1a381a08150818031 1 10 (143232695550819) box17503_11_gram1610 box17503_11_gram1611
private theorem box17503_11_gram1609_checked : box17503_11_gram1609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1605_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1609_run box17503_11_gram1609_left_eq box17503_11_gram1609_right_eq box17503_11_gram1610_checked box17503_11_gram1611_checked

def box17503_11_gram1605 : Tree 11 := .split 2 0xa94191a8 1 8 (187267179800668) box17503_11_gram1606 box17503_11_gram1609
private theorem box17503_11_gram1605_checked : box17503_11_gram1605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1604_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1605_run box17503_11_gram1605_left_eq box17503_11_gram1605_right_eq box17503_11_gram1606_checked box17503_11_gram1609_checked

private def box17503_11_gram1612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1604_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_11_gram1612_run0 : Option (Grid 11) := box17503_11_gram1612_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1612_run0_eq : (box17503_11_gram1604_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_11_gram1612_run0 := by decide +kernel

private theorem box17503_11_gram1612_run : box17503_11_gram1604_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_11_gram1612_run0 :=
  box17503_11_gram1612_run0_eq

private def box17503_11_gram1612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1612_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1612_left : Option (Grid 11) := box17503_11_gram1612_leftRows.map Grid.ofRows
private theorem box17503_11_gram1612_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1612_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1612_left := by decide +kernel

private def box17503_11_gram1612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1612_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1612_right : Option (Grid 11) := box17503_11_gram1612_rightRows.map Grid.ofRows
private theorem box17503_11_gram1612_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1612_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1612_right := by decide +kernel

private def box17503_11_gram1613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1612_left.bind (run row17503Orientation.signs 8 0x9183a25193a851a8a3815081a94190318031))).map Grid.toRows)
private def box17503_11_gram1613_run0 : Option (Grid 11) := box17503_11_gram1613_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1613_run0_eq : (box17503_11_gram1612_left.bind (run row17503Orientation.signs 8 0x9183a25193a851a8a3815081a94190318031)) = box17503_11_gram1613_run0 := by decide +kernel

private def box17503_11_gram1613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1613_run0.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_11_gram1613_run8 : Option (Grid 11) := box17503_11_gram1613_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1613_run8_eq : (box17503_11_gram1613_run0.bind (run row17503Orientation.signs 1 0x9183)) = box17503_11_gram1613_run8 := by decide +kernel

private theorem box17503_11_gram1613_run : box17503_11_gram1612_left.bind (run row17503Orientation.signs 9 0x9183a25193a851a8a3815081a94190318031) = box17503_11_gram1613_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9183a25193a851a8a3815081a94190318031 box17503_11_gram1613_run0_eq (box17503_11_gram1613_run8_eq)

private def box17503_11_gram1613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1613_run8 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1613_left : Option (Grid 11) := box17503_11_gram1613_leftRows.map Grid.ofRows
private theorem box17503_11_gram1613_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1613_run8 0 0 1 10 (143232695550819) false = box17503_11_gram1613_left := by decide +kernel

private def box17503_11_gram1613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1613_run8 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1613_right : Option (Grid 11) := box17503_11_gram1613_rightRows.map Grid.ofRows
private theorem box17503_11_gram1613_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1613_run8 0 0 1 10 (143232695550819) true = box17503_11_gram1613_right := by decide +kernel

private def box17503_11_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1613_left.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a850a8918484a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1614_run0 : Option (Grid 11) := box17503_11_gram1614_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run0_eq : (box17503_11_gram1613_left.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a850a8918484a140a1a381a081a941)) = box17503_11_gram1614_run0 := by decide +kernel

private def box17503_11_gram1614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_run0.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_11_gram1614_run8 : Option (Grid 11) := box17503_11_gram1614_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run8_eq : (box17503_11_gram1614_run0.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a8)) = box17503_11_gram1614_run8 := by decide +kernel

private def box17503_11_gram1614_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_run8.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1614_run16 : Option (Grid 11) := box17503_11_gram1614_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run16_eq : (box17503_11_gram1614_run8.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0)) = box17503_11_gram1614_run16 := by decide +kernel

private def box17503_11_gram1614_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_run16.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1614_run24 : Option (Grid 11) := box17503_11_gram1614_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run24_eq : (box17503_11_gram1614_run16.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285)) = box17503_11_gram1614_run24 := by decide +kernel

private def box17503_11_gram1614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_run24.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a28592859183))).map Grid.toRows)
private def box17503_11_gram1614_run32 : Option (Grid 11) := box17503_11_gram1614_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run32_eq : (box17503_11_gram1614_run24.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a28592859183)) = box17503_11_gram1614_run32 := by decide +kernel

private def box17503_11_gram1614_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_run32.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8))).map Grid.toRows)
private def box17503_11_gram1614_run40 : Option (Grid 11) := box17503_11_gram1614_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run40_eq : (box17503_11_gram1614_run32.bind (run row17503Orientation.signs 8 0x95a84098928595439052438182a08490a98090a8)) = box17503_11_gram1614_run40 := by decide +kernel

private def box17503_11_gram1614_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_run40.bind (run row17503Orientation.signs 2 0x95a84098))).map Grid.toRows)
private def box17503_11_gram1614_run48 : Option (Grid 11) := box17503_11_gram1614_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1614_run48_eq : (box17503_11_gram1614_run40.bind (run row17503Orientation.signs 2 0x95a84098)) = box17503_11_gram1614_run48 := by decide +kernel

private theorem box17503_11_gram1614_run : box17503_11_gram1613_left.bind (run row17503Orientation.signs 50 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a850a8918484a140a1a381a081a941) = box17503_11_gram1614_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a850a8918484a140a1a381a081a941 box17503_11_gram1614_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a8 box17503_11_gram1614_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0 box17503_11_gram1614_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285 box17503_11_gram1614_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a28592859183 box17503_11_gram1614_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x95a84098928595439052438182a08490a98090a8 box17503_11_gram1614_run40_eq (box17503_11_gram1614_run48_eq))))))

private def box17503_11_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1614_run48 0 0 8 10 (-30945857207869) false).map Grid.toRows)
private def box17503_11_gram1614_left : Option (Grid 11) := box17503_11_gram1614_leftRows.map Grid.ofRows
private theorem box17503_11_gram1614_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1614_run48 0 0 8 10 (-30945857207869) false = box17503_11_gram1614_left := by decide +kernel

private def box17503_11_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1614_run48 0 0 8 10 (-30945857207869) true).map Grid.toRows)
private def box17503_11_gram1614_right : Option (Grid 11) := box17503_11_gram1614_rightRows.map Grid.ofRows
private theorem box17503_11_gram1614_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1614_run48 0 0 8 10 (-30945857207869) true = box17503_11_gram1614_right := by decide +kernel

private def box17503_11_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_left.bind (run row17503Orientation.signs 5 0xa8418490905240a1a041))).map Grid.toRows)
private def box17503_11_gram1615_run0 : Option (Grid 11) := box17503_11_gram1615_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1615_run0_eq : (box17503_11_gram1614_left.bind (run row17503Orientation.signs 5 0xa8418490905240a1a041)) = box17503_11_gram1615_run0 := by decide +kernel

private theorem box17503_11_gram1615_run : box17503_11_gram1614_left.bind (run row17503Orientation.signs 5 0xa8418490905240a1a041) = box17503_11_gram1615_run0 :=
  box17503_11_gram1615_run0_eq

def box17503_11_gram1615 : Tree 11 := .close 5 0xa8418490905240a1a041
private theorem box17503_11_gram1615_checked : box17503_11_gram1615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1614_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1615_run (by decide +kernel)

private def box17503_11_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1614_right.bind (run row17503Orientation.signs 8 0x841040988094905284a140a1a081a0418490))).map Grid.toRows)
private def box17503_11_gram1616_run0 : Option (Grid 11) := box17503_11_gram1616_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1616_run0_eq : (box17503_11_gram1614_right.bind (run row17503Orientation.signs 8 0x841040988094905284a140a1a081a0418490)) = box17503_11_gram1616_run0 := by decide +kernel

private def box17503_11_gram1616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1616_run0.bind (run row17503Orientation.signs 1 0x8410))).map Grid.toRows)
private def box17503_11_gram1616_run8 : Option (Grid 11) := box17503_11_gram1616_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1616_run8_eq : (box17503_11_gram1616_run0.bind (run row17503Orientation.signs 1 0x8410)) = box17503_11_gram1616_run8 := by decide +kernel

private theorem box17503_11_gram1616_run : box17503_11_gram1614_right.bind (run row17503Orientation.signs 9 0x841040988094905284a140a1a081a0418490) = box17503_11_gram1616_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x841040988094905284a140a1a081a0418490 box17503_11_gram1616_run0_eq (box17503_11_gram1616_run8_eq)

def box17503_11_gram1616 : Tree 11 := .close 9 0x841040988094905284a140a1a081a0418490
private theorem box17503_11_gram1616_checked : box17503_11_gram1616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1614_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1616_run (by decide +kernel)

def box17503_11_gram1614 : Tree 11 := .split 50 0x95a84098928595439052438182a08490a98090a8a28592859052a94182a0a2859285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a28582a0a28582a0954354a14381a25193a853a851a850a8918484a140a1a381a081a941 8 10 (-30945857207869) box17503_11_gram1615 box17503_11_gram1616
private theorem box17503_11_gram1614_checked : box17503_11_gram1614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1613_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1614_run box17503_11_gram1614_left_eq box17503_11_gram1614_right_eq box17503_11_gram1615_checked box17503_11_gram1616_checked

private def box17503_11_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1613_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a853a851a850a884a140a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1617_run0 : Option (Grid 11) := box17503_11_gram1617_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1617_run0_eq : (box17503_11_gram1613_right.bind (run row17503Orientation.signs 8 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a853a851a850a884a140a1a381a081a941)) = box17503_11_gram1617_run0 := by decide +kernel

private def box17503_11_gram1617_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1617_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a8))).map Grid.toRows)
private def box17503_11_gram1617_run8 : Option (Grid 11) := box17503_11_gram1617_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1617_run8_eq : (box17503_11_gram1617_run0.bind (run row17503Orientation.signs 8 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a8)) = box17503_11_gram1617_run8 := by decide +kernel

private def box17503_11_gram1617_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1617_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a04184904098928551a4905282a095a890a8))).map Grid.toRows)
private def box17503_11_gram1617_run16 : Option (Grid 11) := box17503_11_gram1617_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1617_run16_eq : (box17503_11_gram1617_run8.bind (run row17503Orientation.signs 8 0x9084905250a140a1a04184904098928551a4905282a095a890a8)) = box17503_11_gram1617_run16 := by decide +kernel

private def box17503_11_gram1617_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1617_run16.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041))).map Grid.toRows)
private def box17503_11_gram1617_run24 : Option (Grid 11) := box17503_11_gram1617_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1617_run24_eq : (box17503_11_gram1617_run16.bind (run row17503Orientation.signs 5 0x9084905250a140a1a041)) = box17503_11_gram1617_run24 := by decide +kernel

private theorem box17503_11_gram1617_run : box17503_11_gram1613_right.bind (run row17503Orientation.signs 29 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a853a851a850a884a140a1a381a081a941) = box17503_11_gram1617_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a853a851a850a884a140a1a381a081a941 box17503_11_gram1617_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a8 box17503_11_gram1617_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9084905250a140a1a04184904098928551a4905282a095a890a8 box17503_11_gram1617_run16_eq (box17503_11_gram1617_run24_eq)))

def box17503_11_gram1617 : Tree 11 := .close 29 0x9084905250a140a1a04184904098928551a4905282a095a890a89285a943954354a14381a25182a093a853a851a850a884a140a1a381a081a941
private theorem box17503_11_gram1617_checked : box17503_11_gram1617.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1613_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1617_run (by decide +kernel)

def box17503_11_gram1613 : Tree 11 := .split 9 0x9183a25193a851a8a3815081a94190318031 1 10 (143232695550819) box17503_11_gram1614 box17503_11_gram1617
private theorem box17503_11_gram1613_checked : box17503_11_gram1613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1612_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1613_run box17503_11_gram1613_left_eq box17503_11_gram1613_right_eq box17503_11_gram1614_checked box17503_11_gram1617_checked

private def box17503_11_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1612_right.bind (run row17503Orientation.signs 8 0x93a8a94182a59183a251215093a8a94343819031503193a853a851a850a884a1a381a0815081a9418031))).map Grid.toRows)
private def box17503_11_gram1618_run0 : Option (Grid 11) := box17503_11_gram1618_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1618_run0_eq : (box17503_11_gram1612_right.bind (run row17503Orientation.signs 8 0x93a8a94182a59183a251215093a8a94343819031503193a853a851a850a884a1a381a0815081a9418031)) = box17503_11_gram1618_run0 := by decide +kernel

private def box17503_11_gram1618_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1618_run0.bind (run row17503Orientation.signs 8 0x93a8a94182a59183a251215093a8a94343819031503193a853a8))).map Grid.toRows)
private def box17503_11_gram1618_run8 : Option (Grid 11) := box17503_11_gram1618_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1618_run8_eq : (box17503_11_gram1618_run0.bind (run row17503Orientation.signs 8 0x93a8a94182a59183a251215093a8a94343819031503193a853a8)) = box17503_11_gram1618_run8 := by decide +kernel

private def box17503_11_gram1618_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1618_run8.bind (run row17503Orientation.signs 5 0x93a8a94182a59183a251))).map Grid.toRows)
private def box17503_11_gram1618_run16 : Option (Grid 11) := box17503_11_gram1618_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1618_run16_eq : (box17503_11_gram1618_run8.bind (run row17503Orientation.signs 5 0x93a8a94182a59183a251)) = box17503_11_gram1618_run16 := by decide +kernel

private theorem box17503_11_gram1618_run : box17503_11_gram1612_right.bind (run row17503Orientation.signs 21 0x93a8a94182a59183a251215093a8a94343819031503193a853a851a850a884a1a381a0815081a9418031) = box17503_11_gram1618_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a94182a59183a251215093a8a94343819031503193a853a851a850a884a1a381a0815081a9418031 box17503_11_gram1618_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a94182a59183a251215093a8a94343819031503193a853a8 box17503_11_gram1618_run8_eq (box17503_11_gram1618_run16_eq))

private def box17503_11_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1618_run16 0 0 1 10 (143232695550819) false).map Grid.toRows)
private def box17503_11_gram1618_left : Option (Grid 11) := box17503_11_gram1618_leftRows.map Grid.ofRows
private theorem box17503_11_gram1618_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1618_run16 0 0 1 10 (143232695550819) false = box17503_11_gram1618_left := by decide +kernel

private def box17503_11_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1618_run16 0 0 1 10 (143232695550819) true).map Grid.toRows)
private def box17503_11_gram1618_right : Option (Grid 11) := box17503_11_gram1618_rightRows.map Grid.ofRows
private theorem box17503_11_gram1618_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1618_run16 0 0 1 10 (143232695550819) true = box17503_11_gram1618_right := by decide +kernel

private def box17503_11_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1618_left.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285954384a154a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_11_gram1619_run0 : Option (Grid 11) := box17503_11_gram1619_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1619_run0_eq : (box17503_11_gram1618_left.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285954384a154a140a1a381a081a251a941)) = box17503_11_gram1619_run0 := by decide +kernel

private def box17503_11_gram1619_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1619_run0.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285))).map Grid.toRows)
private def box17503_11_gram1619_run8 : Option (Grid 11) := box17503_11_gram1619_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1619_run8_eq : (box17503_11_gram1619_run0.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285)) = box17503_11_gram1619_run8 := by decide +kernel

private def box17503_11_gram1619_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1619_run8.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381))).map Grid.toRows)
private def box17503_11_gram1619_run16 : Option (Grid 11) := box17503_11_gram1619_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1619_run16_eq : (box17503_11_gram1619_run8.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381)) = box17503_11_gram1619_run16 := by decide +kernel

private def box17503_11_gram1619_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1619_run16.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a0418490))).map Grid.toRows)
private def box17503_11_gram1619_run24 : Option (Grid 11) := box17503_11_gram1619_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1619_run24_eq : (box17503_11_gram1619_run16.bind (run row17503Orientation.signs 8 0x8094905250a1a04195a84098a9435043905240a14381a0418490)) = box17503_11_gram1619_run24 := by decide +kernel

private def box17503_11_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1619_run24.bind (run row17503Orientation.signs 5 0x8094905250a1a04195a8))).map Grid.toRows)
private def box17503_11_gram1619_run32 : Option (Grid 11) := box17503_11_gram1619_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1619_run32_eq : (box17503_11_gram1619_run24.bind (run row17503Orientation.signs 5 0x8094905250a1a04195a8)) = box17503_11_gram1619_run32 := by decide +kernel

private theorem box17503_11_gram1619_run : box17503_11_gram1618_left.bind (run row17503Orientation.signs 37 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285954384a154a140a1a381a081a251a941) = box17503_11_gram1619_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285954384a154a140a1a381a081a251a941 box17503_11_gram1619_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285 box17503_11_gram1619_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381 box17503_11_gram1619_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250a1a04195a84098a9435043905240a14381a0418490 box17503_11_gram1619_run24_eq (box17503_11_gram1619_run32_eq))))

def box17503_11_gram1619 : Tree 11 := .close 37 0x8094905250a1a04195a84098a9435043905240a14381a041849095a840989285a9439043905254a14381503182a095a893a853a851a850a89285954384a154a140a1a381a081a251a941
private theorem box17503_11_gram1619_checked : box17503_11_gram1619.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1618_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1619_run (by decide +kernel)

private def box17503_11_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1618_right.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a49183a943954384a154a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1620_run0 : Option (Grid 11) := box17503_11_gram1620_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run0_eq : (box17503_11_gram1618_right.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a49183a943954384a154a140a1a381a081)) = box17503_11_gram1620_run0 := by decide +kernel

private def box17503_11_gram1620_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run0.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a4))).map Grid.toRows)
private def box17503_11_gram1620_run8 : Option (Grid 11) := box17503_11_gram1620_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run8_eq : (box17503_11_gram1620_run0.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a4)) = box17503_11_gram1620_run8 := by decide +kernel

private def box17503_11_gram1620_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run8.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031))).map Grid.toRows)
private def box17503_11_gram1620_run16 : Option (Grid 11) := box17503_11_gram1620_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run16_eq : (box17503_11_gram1620_run8.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031)) = box17503_11_gram1620_run16 := by decide +kernel

private def box17503_11_gram1620_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run16.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4))).map Grid.toRows)
private def box17503_11_gram1620_run24 : Option (Grid 11) := box17503_11_gram1620_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run24_eq : (box17503_11_gram1620_run16.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4)) = box17503_11_gram1620_run24 := by decide +kernel

private def box17503_11_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run24.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041))).map Grid.toRows)
private def box17503_11_gram1620_run32 : Option (Grid 11) := box17503_11_gram1620_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run32_eq : (box17503_11_gram1620_run24.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041)) = box17503_11_gram1620_run32 := by decide +kernel

private def box17503_11_gram1620_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run32.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8))).map Grid.toRows)
private def box17503_11_gram1620_run40 : Option (Grid 11) := box17503_11_gram1620_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run40_eq : (box17503_11_gram1620_run32.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8)) = box17503_11_gram1620_run40 := by decide +kernel

private def box17503_11_gram1620_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run40.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a041))).map Grid.toRows)
private def box17503_11_gram1620_run48 : Option (Grid 11) := box17503_11_gram1620_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run48_eq : (box17503_11_gram1620_run40.bind (run row17503Orientation.signs 8 0x20544293924350435092905254a192a150a1a2514251a041)) = box17503_11_gram1620_run48 := by decide +kernel

private def box17503_11_gram1620_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1620_run48.bind (run row17503Orientation.signs 4 0x2054429392435043))).map Grid.toRows)
private def box17503_11_gram1620_run56 : Option (Grid 11) := box17503_11_gram1620_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1620_run56_eq : (box17503_11_gram1620_run48.bind (run row17503Orientation.signs 4 0x2054429392435043)) = box17503_11_gram1620_run56 := by decide +kernel

private theorem box17503_11_gram1620_run : box17503_11_gram1618_right.bind (run row17503Orientation.signs 60 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a49183a943954384a154a140a1a381a081) = box17503_11_gram1620_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a49183a943954384a154a140a1a381a081 box17503_11_gram1620_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a4 box17503_11_gram1620_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031 box17503_11_gram1620_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4 box17503_11_gram1620_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041 box17503_11_gram1620_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8 box17503_11_gram1620_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x20544293924350435092905254a192a150a1a2514251a041 box17503_11_gram1620_run48_eq (box17503_11_gram1620_run56_eq)))))))

def box17503_11_gram1620 : Tree 11 := .close 60 0x20544293924350435092905254a192a150a1a2514251a04121a0913043104210321093a891a890a8a0984098a943905250a14381a251a041503121a0849095a893a84098928551a4a943905254a192a14381a251a9415031215095a893a853a851a850a891a451a49183a943954384a154a140a1a381a081
private theorem box17503_11_gram1620_checked : box17503_11_gram1620.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1618_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1620_run (by decide +kernel)

def box17503_11_gram1618 : Tree 11 := .split 21 0x93a8a94182a59183a251215093a8a94343819031503193a853a851a850a884a1a381a0815081a9418031 1 10 (143232695550819) box17503_11_gram1619 box17503_11_gram1620
private theorem box17503_11_gram1618_checked : box17503_11_gram1618.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1612_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1618_run box17503_11_gram1618_left_eq box17503_11_gram1618_right_eq box17503_11_gram1619_checked box17503_11_gram1620_checked

def box17503_11_gram1612 : Tree 11 := .split 1 0x9381 1 8 (187267179800668) box17503_11_gram1613 box17503_11_gram1618
private theorem box17503_11_gram1612_checked : box17503_11_gram1612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1604_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1612_run box17503_11_gram1612_left_eq box17503_11_gram1612_right_eq box17503_11_gram1613_checked box17503_11_gram1618_checked

def box17503_11_gram1604 : Tree 11 := .split 5 0x9183938191a451a49183 8 10 (-37184014893588) box17503_11_gram1605 box17503_11_gram1612
theorem box17503_11_gram1604_checked : box17503_11_gram1604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1584_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1604_run box17503_11_gram1604_left_eq box17503_11_gram1604_right_eq box17503_11_gram1605_checked box17503_11_gram1612_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
