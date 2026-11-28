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
private def box17503_12_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1633_left.bind (run row17503Orientation.signs 7 0x84a0a0814031a083a38143818031))).map Grid.toRows)
private def box17503_12_gram1634_run0 : Option (Grid 11) := box17503_12_gram1634_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1634_run0_eq : (box17503_12_gram1633_left.bind (run row17503Orientation.signs 7 0x84a0a0814031a083a38143818031)) = box17503_12_gram1634_run0 := by decide +kernel

private theorem box17503_12_gram1634_run : box17503_12_gram1633_left.bind (run row17503Orientation.signs 7 0x84a0a0814031a083a38143818031) = box17503_12_gram1634_run0 :=
  box17503_12_gram1634_run0_eq

private def box17503_12_gram1634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1634_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1634_left : Option (Grid 11) := box17503_12_gram1634_leftRows.map Grid.ofRows
private theorem box17503_12_gram1634_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1634_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1634_left := by decide +kernel

private def box17503_12_gram1634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1634_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1634_right : Option (Grid 11) := box17503_12_gram1634_rightRows.map Grid.ofRows
private theorem box17503_12_gram1634_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1634_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1634_right := by decide +kernel

private def box17503_12_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1634_left.bind (run row17503Orientation.signs 7 0x9041918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_12_gram1635_run0 : Option (Grid 11) := box17503_12_gram1635_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1635_run0_eq : (box17503_12_gram1634_left.bind (run row17503Orientation.signs 7 0x9041918487a384a140a1a381a081)) = box17503_12_gram1635_run0 := by decide +kernel

private theorem box17503_12_gram1635_run : box17503_12_gram1634_left.bind (run row17503Orientation.signs 7 0x9041918487a384a140a1a381a081) = box17503_12_gram1635_run0 :=
  box17503_12_gram1635_run0_eq

private def box17503_12_gram1635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1635_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1635_left : Option (Grid 11) := box17503_12_gram1635_leftRows.map Grid.ofRows
private theorem box17503_12_gram1635_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1635_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1635_left := by decide +kernel

private def box17503_12_gram1635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1635_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1635_right : Option (Grid 11) := box17503_12_gram1635_rightRows.map Grid.ofRows
private theorem box17503_12_gram1635_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1635_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1635_right := by decide +kernel

private def box17503_12_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1635_left.bind (run row17503Orientation.signs 8 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8a08775a1a25175a871a851a870a887a1))).map Grid.toRows)
private def box17503_12_gram1636_run0 : Option (Grid 11) := box17503_12_gram1636_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1636_run0_eq : (box17503_12_gram1635_left.bind (run row17503Orientation.signs 8 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8a08775a1a25175a871a851a870a887a1)) = box17503_12_gram1636_run0 := by decide +kernel

private def box17503_12_gram1636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1636_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8))).map Grid.toRows)
private def box17503_12_gram1636_run8 : Option (Grid 11) := box17503_12_gram1636_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1636_run8_eq : (box17503_12_gram1636_run0.bind (run row17503Orientation.signs 8 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8)) = box17503_12_gram1636_run8 := by decide +kernel

private def box17503_12_gram1636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1636_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a1a92121a095809276a2857285918490849781))).map Grid.toRows)
private def box17503_12_gram1636_run16 : Option (Grid 11) := box17503_12_gram1636_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1636_run16_eq : (box17503_12_gram1636_run8.bind (run row17503Orientation.signs 8 0x8094905295a192a1a92121a095809276a2857285918490849781)) = box17503_12_gram1636_run16 := by decide +kernel

private def box17503_12_gram1636_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1636_run16.bind (run row17503Orientation.signs 5 0x8094905295a192a1a921))).map Grid.toRows)
private def box17503_12_gram1636_run24 : Option (Grid 11) := box17503_12_gram1636_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1636_run24_eq : (box17503_12_gram1636_run16.bind (run row17503Orientation.signs 5 0x8094905295a192a1a921)) = box17503_12_gram1636_run24 := by decide +kernel

private theorem box17503_12_gram1636_run : box17503_12_gram1635_left.bind (run row17503Orientation.signs 29 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8a08775a1a25175a871a851a870a887a1) = box17503_12_gram1636_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8a08775a1a25175a871a851a870a887a1 box17503_12_gram1636_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8 box17503_12_gram1636_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905295a192a1a92121a095809276a2857285918490849781 box17503_12_gram1636_run16_eq (box17503_12_gram1636_run24_eq)))

def box17503_12_gram1636 : Tree 11 := .close 29 0x8094905295a192a1a92121a095809276a285728591849084978184a082a0a285918340a1938182a050a8a08775a1a25175a871a851a870a887a1
private theorem box17503_12_gram1636_checked : box17503_12_gram1636.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1635_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1636_run (by decide +kernel)

private def box17503_12_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1635_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a25154a851a870a8918487a384a140a1a081))).map Grid.toRows)
private def box17503_12_gram1637_run0 : Option (Grid 11) := box17503_12_gram1637_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1637_run0_eq : (box17503_12_gram1635_right.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a25154a851a870a8918487a384a140a1a081)) = box17503_12_gram1637_run0 := by decide +kernel

private def box17503_12_gram1637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1637_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a251))).map Grid.toRows)
private def box17503_12_gram1637_run8 : Option (Grid 11) := box17503_12_gram1637_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1637_run8_eq : (box17503_12_gram1637_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a251)) = box17503_12_gram1637_run8 := by decide +kernel

private def box17503_12_gram1637_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1637_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8))).map Grid.toRows)
private def box17503_12_gram1637_run16 : Option (Grid 11) := box17503_12_gram1637_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1637_run16_eq : (box17503_12_gram1637_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8)) = box17503_12_gram1637_run16 := by decide +kernel

private def box17503_12_gram1637_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1637_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a285))).map Grid.toRows)
private def box17503_12_gram1637_run24 : Option (Grid 11) := box17503_12_gram1637_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1637_run24_eq : (box17503_12_gram1637_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a251a92184a021a095809276a285)) = box17503_12_gram1637_run24 := by decide +kernel

private def box17503_12_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1637_run24.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_12_gram1637_run32 : Option (Grid 11) := box17503_12_gram1637_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1637_run32_eq : (box17503_12_gram1637_run24.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_12_gram1637_run32 := by decide +kernel

private theorem box17503_12_gram1637_run : box17503_12_gram1635_right.bind (run row17503Orientation.signs 34 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a25154a851a870a8918487a384a140a1a081) = box17503_12_gram1637_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a25154a851a870a8918487a384a140a1a081 box17503_12_gram1637_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a251 box17503_12_gram1637_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8 box17503_12_gram1637_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a251a92184a021a095809276a285 box17503_12_gram1637_run24_eq (box17503_12_gram1637_run32_eq))))

def box17503_12_gram1637 : Tree 11 := .close 34 0x8094905292a1a251a92184a021a095809276a2857285a97474a140a1978182a071a850a8a0879084918387a175a193817451a25154a851a870a8918487a384a140a1a081
private theorem box17503_12_gram1637_checked : box17503_12_gram1637.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1635_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1637_run (by decide +kernel)

def box17503_12_gram1635 : Tree 11 := .split 7 0x9041918487a384a140a1a381a081 8 10 (-38253123114219) box17503_12_gram1636 box17503_12_gram1637
private theorem box17503_12_gram1635_checked : box17503_12_gram1635.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1634_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1635_run box17503_12_gram1635_left_eq box17503_12_gram1635_right_eq box17503_12_gram1636_checked box17503_12_gram1637_checked

private def box17503_12_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1634_right.bind (run row17503Orientation.signs 4 0x918351a4918484a1))).map Grid.toRows)
private def box17503_12_gram1638_run0 : Option (Grid 11) := box17503_12_gram1638_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1638_run0_eq : (box17503_12_gram1634_right.bind (run row17503Orientation.signs 4 0x918351a4918484a1)) = box17503_12_gram1638_run0 := by decide +kernel

private theorem box17503_12_gram1638_run : box17503_12_gram1634_right.bind (run row17503Orientation.signs 4 0x918351a4918484a1) = box17503_12_gram1638_run0 :=
  box17503_12_gram1638_run0_eq

private def box17503_12_gram1638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1638_run0 0 0 8 10 (-38253123114219) false).map Grid.toRows)
private def box17503_12_gram1638_left : Option (Grid 11) := box17503_12_gram1638_leftRows.map Grid.ofRows
private theorem box17503_12_gram1638_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1638_run0 0 0 8 10 (-38253123114219) false = box17503_12_gram1638_left := by decide +kernel

private def box17503_12_gram1638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1638_run0 0 0 8 10 (-38253123114219) true).map Grid.toRows)
private def box17503_12_gram1638_right : Option (Grid 11) := box17503_12_gram1638_rightRows.map Grid.ofRows
private theorem box17503_12_gram1638_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1638_run0 0 0 8 10 (-38253123114219) true = box17503_12_gram1638_right := by decide +kernel

private def box17503_12_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1638_left.bind (run row17503Orientation.signs 8 0x75a887a174a1745187a575a154a1a25151a8))).map Grid.toRows)
private def box17503_12_gram1639_run0 : Option (Grid 11) := box17503_12_gram1639_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1639_run0_eq : (box17503_12_gram1638_left.bind (run row17503Orientation.signs 8 0x75a887a174a1745187a575a154a1a25151a8)) = box17503_12_gram1639_run0 := by decide +kernel

private def box17503_12_gram1639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1639_run0.bind (run row17503Orientation.signs 1 0x75a8))).map Grid.toRows)
private def box17503_12_gram1639_run8 : Option (Grid 11) := box17503_12_gram1639_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1639_run8_eq : (box17503_12_gram1639_run0.bind (run row17503Orientation.signs 1 0x75a8)) = box17503_12_gram1639_run8 := by decide +kernel

private theorem box17503_12_gram1639_run : box17503_12_gram1638_left.bind (run row17503Orientation.signs 9 0x75a887a174a1745187a575a154a1a25151a8) = box17503_12_gram1639_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a887a174a1745187a575a154a1a25151a8 box17503_12_gram1639_run0_eq (box17503_12_gram1639_run8_eq)

private def box17503_12_gram1639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1639_run8 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1639_left : Option (Grid 11) := box17503_12_gram1639_leftRows.map Grid.ofRows
private theorem box17503_12_gram1639_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1639_run8 0 0 1 8 (163608991697155) false = box17503_12_gram1639_left := by decide +kernel

private def box17503_12_gram1639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1639_run8 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1639_right : Option (Grid 11) := box17503_12_gram1639_rightRows.map Grid.ofRows
private theorem box17503_12_gram1639_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1639_run8 0 0 1 8 (163608991697155) true = box17503_12_gram1639_right := by decide +kernel

private def box17503_12_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1639_left.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183708387a184a1a3819381a08140818031))).map Grid.toRows)
private def box17503_12_gram1640_run0 : Option (Grid 11) := box17503_12_gram1640_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1640_run0_eq : (box17503_12_gram1639_left.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183708387a184a1a3819381a08140818031)) = box17503_12_gram1640_run0 := by decide +kernel

private def box17503_12_gram1640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1640_run0.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183))).map Grid.toRows)
private def box17503_12_gram1640_run8 : Option (Grid 11) := box17503_12_gram1640_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1640_run8_eq : (box17503_12_gram1640_run0.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183)) = box17503_12_gram1640_run8 := by decide +kernel

private def box17503_12_gram1640_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1640_run8.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a02150))).map Grid.toRows)
private def box17503_12_gram1640_run16 : Option (Grid 11) := box17503_12_gram1640_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1640_run16_eq : (box17503_12_gram1640_run8.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a02150)) = box17503_12_gram1640_run16 := by decide +kernel

private def box17503_12_gram1640_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1640_run16.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a1))).map Grid.toRows)
private def box17503_12_gram1640_run24 : Option (Grid 11) := box17503_12_gram1640_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1640_run24_eq : (box17503_12_gram1640_run16.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a1)) = box17503_12_gram1640_run24 := by decide +kernel

private def box17503_12_gram1640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1640_run24.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276))).map Grid.toRows)
private def box17503_12_gram1640_run32 : Option (Grid 11) := box17503_12_gram1640_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1640_run32_eq : (box17503_12_gram1640_run24.bind (run row17503Orientation.signs 8 0x93429381438184a042a032404298a0879276)) = box17503_12_gram1640_run32 := by decide +kernel

private def box17503_12_gram1640_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1640_run32.bind (run row17503Orientation.signs 1 0x9342))).map Grid.toRows)
private def box17503_12_gram1640_run40 : Option (Grid 11) := box17503_12_gram1640_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1640_run40_eq : (box17503_12_gram1640_run32.bind (run row17503Orientation.signs 1 0x9342)) = box17503_12_gram1640_run40 := by decide +kernel

private theorem box17503_12_gram1640_run : box17503_12_gram1639_left.bind (run row17503Orientation.signs 41 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183708387a184a1a3819381a08140818031) = box17503_12_gram1640_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183708387a184a1a3819381a08140818031 box17503_12_gram1640_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183 box17503_12_gram1640_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a02150 box17503_12_gram1640_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a1 box17503_12_gram1640_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x93429381438184a042a032404298a0879276 box17503_12_gram1640_run32_eq (box17503_12_gram1640_run40_eq)))))

def box17503_12_gram1640 : Tree 11 := .close 41 0x93429381438184a042a032404298a0879276a2859285728591849183954375a154a19781938143814081425184a082a0215053a871a851a870a850a8a08791849183708387a184a1a3819381a08140818031
private theorem box17503_12_gram1640_checked : box17503_12_gram1640.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1639_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1640_run (by decide +kernel)

private def box17503_12_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1639_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a870a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1641_run0 : Option (Grid 11) := box17503_12_gram1641_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run0_eq : (box17503_12_gram1639_right.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a870a89184918384a1a3819381a0818031)) = box17503_12_gram1641_run0 := by decide +kernel

private def box17503_12_gram1641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1641_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a8))).map Grid.toRows)
private def box17503_12_gram1641_run8 : Option (Grid 11) := box17503_12_gram1641_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run8_eq : (box17503_12_gram1641_run0.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a8)) = box17503_12_gram1641_run8 := by decide +kernel

private def box17503_12_gram1641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1641_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a2859183))).map Grid.toRows)
private def box17503_12_gram1641_run16 : Option (Grid 11) := box17503_12_gram1641_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run16_eq : (box17503_12_gram1641_run8.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a2859183)) = box17503_12_gram1641_run16 := by decide +kernel

private def box17503_12_gram1641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1641_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543))).map Grid.toRows)
private def box17503_12_gram1641_run24 : Option (Grid 11) := box17503_12_gram1641_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run24_eq : (box17503_12_gram1641_run16.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543)) = box17503_12_gram1641_run24 := by decide +kernel

private def box17503_12_gram1641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1641_run24.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a2859285607297627251))).map Grid.toRows)
private def box17503_12_gram1641_run32 : Option (Grid 11) := box17503_12_gram1641_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run32_eq : (box17503_12_gram1641_run24.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980729692769076a2859285607297627251)) = box17503_12_gram1641_run32 := by decide +kernel

private def box17503_12_gram1641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1641_run32.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980))).map Grid.toRows)
private def box17503_12_gram1641_run40 : Option (Grid 11) := box17503_12_gram1641_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run40_eq : (box17503_12_gram1641_run32.bind (run row17503Orientation.signs 8 0x21977296927697a491a49762725121a0a980)) = box17503_12_gram1641_run40 := by decide +kernel

private def box17503_12_gram1641_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1641_run40.bind (run row17503Orientation.signs 1 0x2197))).map Grid.toRows)
private def box17503_12_gram1641_run48 : Option (Grid 11) := box17503_12_gram1641_run48Rows.map Grid.ofRows
private theorem box17503_12_gram1641_run48_eq : (box17503_12_gram1641_run40.bind (run row17503Orientation.signs 1 0x2197)) = box17503_12_gram1641_run48 := by decide +kernel

private theorem box17503_12_gram1641_run : box17503_12_gram1639_right.bind (run row17503Orientation.signs 49 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a870a89184918384a1a3819381a0818031) = box17503_12_gram1641_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a870a89184918384a1a3819381a0818031 box17503_12_gram1641_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a8 box17503_12_gram1641_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a2859183 box17503_12_gram1641_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543 box17503_12_gram1641_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x21977296927697a491a49762725121a0a980729692769076a2859285607297627251 box17503_12_gram1641_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x21977296927697a491a49762725121a0a980 box17503_12_gram1641_run40_eq (box17503_12_gram1641_run48_eq))))))

def box17503_12_gram1641 : Tree 11 := .close 49 0x21977296927697a491a49762725121a0a980729692769076a285928560729762725182a021a072969276a285928572859543978182a0a2859183938182a0a285918375a154a193814381908182a053a851a870a89184918384a1a3819381a0818031
private theorem box17503_12_gram1641_checked : box17503_12_gram1641.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1639_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1641_run (by decide +kernel)

def box17503_12_gram1639 : Tree 11 := .split 9 0x75a887a174a1745187a575a154a1a25151a8 1 8 (163608991697155) box17503_12_gram1640 box17503_12_gram1641
private theorem box17503_12_gram1639_checked : box17503_12_gram1639.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1638_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1639_run box17503_12_gram1639_left_eq box17503_12_gram1639_right_eq box17503_12_gram1640_checked box17503_12_gram1641_checked

private def box17503_12_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1638_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a870a887a575a1a25151a8918484a1a081))).map Grid.toRows)
private def box17503_12_gram1642_run0 : Option (Grid 11) := box17503_12_gram1642_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1642_run0_eq : (box17503_12_gram1638_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a870a887a575a1a25151a8918484a1a081)) = box17503_12_gram1642_run0 := by decide +kernel

private def box17503_12_gram1642_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1642_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a8))).map Grid.toRows)
private def box17503_12_gram1642_run8 : Option (Grid 11) := box17503_12_gram1642_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1642_run8_eq : (box17503_12_gram1642_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a8)) = box17503_12_gram1642_run8 := by decide +kernel

private def box17503_12_gram1642_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1642_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1642_run16 : Option (Grid 11) := box17503_12_gram1642_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1642_run16_eq : (box17503_12_gram1642_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_12_gram1642_run16 := by decide +kernel

private def box17503_12_gram1642_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1642_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram1642_run24 : Option (Grid 11) := box17503_12_gram1642_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1642_run24_eq : (box17503_12_gram1642_run16.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_12_gram1642_run24 := by decide +kernel

private theorem box17503_12_gram1642_run : box17503_12_gram1638_right.bind (run row17503Orientation.signs 29 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a870a887a575a1a25151a8918484a1a081) = box17503_12_gram1642_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a870a887a575a1a25151a8918484a1a081 box17503_12_gram1642_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a8 box17503_12_gram1642_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_12_gram1642_run16_eq (box17503_12_gram1642_run24_eq)))

private def box17503_12_gram1642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1642_run24 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1642_left : Option (Grid 11) := box17503_12_gram1642_leftRows.map Grid.ofRows
private theorem box17503_12_gram1642_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1642_run24 0 0 1 8 (163608991697155) false = box17503_12_gram1642_left := by decide +kernel

private def box17503_12_gram1642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1642_run24 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1642_right : Option (Grid 11) := box17503_12_gram1642_rightRows.map Grid.ofRows
private theorem box17503_12_gram1642_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1642_run24 0 0 1 8 (163608991697155) true = box17503_12_gram1642_right := by decide +kernel

private def box17503_12_gram1643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1642_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1643_run0 : Option (Grid 11) := box17503_12_gram1643_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1643_run0_eq : (box17503_12_gram1642_left.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031)) = box17503_12_gram1643_run0 := by decide +kernel

private def box17503_12_gram1643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1643_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183))).map Grid.toRows)
private def box17503_12_gram1643_run8 : Option (Grid 11) := box17503_12_gram1643_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1643_run8_eq : (box17503_12_gram1643_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183)) = box17503_12_gram1643_run8 := by decide +kernel

private def box17503_12_gram1643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1643_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381))).map Grid.toRows)
private def box17503_12_gram1643_run16 : Option (Grid 11) := box17503_12_gram1643_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1643_run16_eq : (box17503_12_gram1643_run8.bind (run row17503Orientation.signs 8 0x927692857285954375a154a1978193814381)) = box17503_12_gram1643_run16 := by decide +kernel

private def box17503_12_gram1643_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1643_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_12_gram1643_run24 : Option (Grid 11) := box17503_12_gram1643_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1643_run24_eq : (box17503_12_gram1643_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_12_gram1643_run24 := by decide +kernel

private theorem box17503_12_gram1643_run : box17503_12_gram1642_left.bind (run row17503Orientation.signs 25 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031) = box17503_12_gram1643_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031 box17503_12_gram1643_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183 box17503_12_gram1643_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x927692857285954375a154a1978193814381 box17503_12_gram1643_run16_eq (box17503_12_gram1643_run24_eq)))

def box17503_12_gram1643 : Tree 11 := .close 25 0x927692857285954375a154a197819381438184a082a053a871a851a8a08791849183708387a184a140a1a3819381a0818031
private theorem box17503_12_gram1643_checked : box17503_12_gram1643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1642_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1643_run (by decide +kernel)

private def box17503_12_gram1644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1642_right.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184918384a140a1a3819381a081803182a0))).map Grid.toRows)
private def box17503_12_gram1644_run0 : Option (Grid 11) := box17503_12_gram1644_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1644_run0_eq : (box17503_12_gram1642_right.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184918384a140a1a3819381a081803182a0)) = box17503_12_gram1644_run0 := by decide +kernel

private def box17503_12_gram1644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1644_run0.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184))).map Grid.toRows)
private def box17503_12_gram1644_run8 : Option (Grid 11) := box17503_12_gram1644_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1644_run8_eq : (box17503_12_gram1644_run0.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184)) = box17503_12_gram1644_run8 := by decide +kernel

private def box17503_12_gram1644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1644_run8.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a0))).map Grid.toRows)
private def box17503_12_gram1644_run16 : Option (Grid 11) := box17503_12_gram1644_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1644_run16_eq : (box17503_12_gram1644_run8.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a0)) = box17503_12_gram1644_run16 := by decide +kernel

private def box17503_12_gram1644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1644_run16.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183))).map Grid.toRows)
private def box17503_12_gram1644_run24 : Option (Grid 11) := box17503_12_gram1644_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1644_run24_eq : (box17503_12_gram1644_run16.bind (run row17503Orientation.signs 8 0x43929342938142a0324042989276a2859285728591849183)) = box17503_12_gram1644_run24 := by decide +kernel

private def box17503_12_gram1644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1644_run24.bind (run row17503Orientation.signs 4 0x43929342938142a0))).map Grid.toRows)
private def box17503_12_gram1644_run32 : Option (Grid 11) := box17503_12_gram1644_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1644_run32_eq : (box17503_12_gram1644_run24.bind (run row17503Orientation.signs 4 0x43929342938142a0)) = box17503_12_gram1644_run32 := by decide +kernel

private theorem box17503_12_gram1644_run : box17503_12_gram1642_right.bind (run row17503Orientation.signs 36 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184918384a140a1a3819381a081803182a0) = box17503_12_gram1644_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184918384a140a1a3819381a081803182a0 box17503_12_gram1644_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184 box17503_12_gram1644_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a0 box17503_12_gram1644_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x43929342938142a0324042989276a2859285728591849183 box17503_12_gram1644_run24_eq (box17503_12_gram1644_run32_eq))))

def box17503_12_gram1644 : Tree 11 := .close 36 0x43929342938142a0324042989276a2859285728591849183954375a154a1978193814381408184a082a042a053a871a851a8a087a2859184918384a140a1a3819381a081803182a0
private theorem box17503_12_gram1644_checked : box17503_12_gram1644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1642_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1644_run (by decide +kernel)

def box17503_12_gram1642 : Tree 11 := .split 29 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285918382a0a08787a1938175a870a887a575a1a25151a8918484a1a081 1 8 (163608991697155) box17503_12_gram1643 box17503_12_gram1644
private theorem box17503_12_gram1642_checked : box17503_12_gram1642.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1638_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1642_run box17503_12_gram1642_left_eq box17503_12_gram1642_right_eq box17503_12_gram1643_checked box17503_12_gram1644_checked

def box17503_12_gram1638 : Tree 11 := .split 4 0x918351a4918484a1 8 10 (-38253123114219) box17503_12_gram1639 box17503_12_gram1642
private theorem box17503_12_gram1638_checked : box17503_12_gram1638.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1634_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1638_run box17503_12_gram1638_left_eq box17503_12_gram1638_right_eq box17503_12_gram1639_checked box17503_12_gram1642_checked

def box17503_12_gram1634 : Tree 11 := .split 7 0x84a0a0814031a083a38143818031 1 10 (112815980040712) box17503_12_gram1635 box17503_12_gram1638
theorem box17503_12_gram1634_checked : box17503_12_gram1634.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1633_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1634_run box17503_12_gram1634_left_eq box17503_12_gram1634_right_eq box17503_12_gram1635_checked box17503_12_gram1638_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
