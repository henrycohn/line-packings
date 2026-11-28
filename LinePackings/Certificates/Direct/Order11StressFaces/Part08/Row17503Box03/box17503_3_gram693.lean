module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box03.Bounds

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_3_gram693_run : box17503_3_gram692_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram692_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram692_left

private def box17503_3_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram692_left 0 0 1 10 (118754469714581) false).map Grid.toRows)
private def box17503_3_gram693_left : Option (Grid 11) := box17503_3_gram693_leftRows.map Grid.ofRows
private theorem box17503_3_gram693_left_eq : splitChild? row17503Orientation.signs box17503_3_gram692_left 0 0 1 10 (118754469714581) false = box17503_3_gram693_left := by decide +kernel

private def box17503_3_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram692_left 0 0 1 10 (118754469714581) true).map Grid.toRows)
private def box17503_3_gram693_right : Option (Grid 11) := box17503_3_gram693_rightRows.map Grid.ofRows
private theorem box17503_3_gram693_right_eq : splitChild? row17503Orientation.signs box17503_3_gram692_left 0 0 1 10 (118754469714581) true = box17503_3_gram693_right := by decide +kernel

private def box17503_3_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram693_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_3_gram694_run0 : Option (Grid 11) := box17503_3_gram694_run0Rows.map Grid.ofRows
private theorem box17503_3_gram694_run0_eq : (box17503_3_gram693_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram694_run0 := by decide +kernel

private theorem box17503_3_gram694_run : box17503_3_gram693_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram694_run0 :=
  box17503_3_gram694_run0_eq

private def box17503_3_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram694_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram694_left : Option (Grid 11) := box17503_3_gram694_leftRows.map Grid.ofRows
private theorem box17503_3_gram694_left_eq : splitChild? row17503Orientation.signs box17503_3_gram694_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram694_left := by decide +kernel

private def box17503_3_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram694_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram694_right : Option (Grid 11) := box17503_3_gram694_rightRows.map Grid.ofRows
private theorem box17503_3_gram694_right_eq : splitChild? row17503Orientation.signs box17503_3_gram694_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram694_right := by decide +kernel

private def box17503_3_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram694_left.bind (run row17503Orientation.signs 3 0x53a884a1a381))).map Grid.toRows)
private def box17503_3_gram695_run0 : Option (Grid 11) := box17503_3_gram695_run0Rows.map Grid.ofRows
private theorem box17503_3_gram695_run0_eq : (box17503_3_gram694_left.bind (run row17503Orientation.signs 3 0x53a884a1a381)) = box17503_3_gram695_run0 := by decide +kernel

private theorem box17503_3_gram695_run : box17503_3_gram694_left.bind (run row17503Orientation.signs 3 0x53a884a1a381) = box17503_3_gram695_run0 :=
  box17503_3_gram695_run0_eq

private def box17503_3_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram695_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram695_left : Option (Grid 11) := box17503_3_gram695_leftRows.map Grid.ofRows
private theorem box17503_3_gram695_left_eq : splitChild? row17503Orientation.signs box17503_3_gram695_run0 0 0 1 8 (121256414159129) false = box17503_3_gram695_left := by decide +kernel

private def box17503_3_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram695_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram695_right : Option (Grid 11) := box17503_3_gram695_rightRows.map Grid.ofRows
private theorem box17503_3_gram695_right_eq : splitChild? row17503Orientation.signs box17503_3_gram695_run0 0 0 1 8 (121256414159129) true = box17503_3_gram695_right := by decide +kernel

private def box17503_3_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram695_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a081408187318031))).map Grid.toRows)
private def box17503_3_gram696_run0 : Option (Grid 11) := box17503_3_gram696_run0Rows.map Grid.ofRows
private theorem box17503_3_gram696_run0_eq : (box17503_3_gram695_left.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a081408187318031)) = box17503_3_gram696_run0 := by decide +kernel

private def box17503_3_gram696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram696_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a8))).map Grid.toRows)
private def box17503_3_gram696_run8 : Option (Grid 11) := box17503_3_gram696_run8Rows.map Grid.ofRows
private theorem box17503_3_gram696_run8_eq : (box17503_3_gram696_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a8)) = box17503_3_gram696_run8 := by decide +kernel

private def box17503_3_gram696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram696_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a2))).map Grid.toRows)
private def box17503_3_gram696_run16 : Option (Grid 11) := box17503_3_gram696_run16Rows.map Grid.ofRows
private theorem box17503_3_gram696_run16_eq : (box17503_3_gram696_run8.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a2)) = box17503_3_gram696_run16 := by decide +kernel

private def box17503_3_gram696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram696_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8))).map Grid.toRows)
private def box17503_3_gram696_run24 : Option (Grid 11) := box17503_3_gram696_run24Rows.map Grid.ofRows
private theorem box17503_3_gram696_run24_eq : (box17503_3_gram696_run16.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8)) = box17503_3_gram696_run24 := by decide +kernel

private def box17503_3_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram696_run24.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a251))).map Grid.toRows)
private def box17503_3_gram696_run32 : Option (Grid 11) := box17503_3_gram696_run32Rows.map Grid.ofRows
private theorem box17503_3_gram696_run32_eq : (box17503_3_gram696_run24.bind (run row17503Orientation.signs 8 0x8094905292a1a9814081a8719571a251)) = box17503_3_gram696_run32 := by decide +kernel

private theorem box17503_3_gram696_run : box17503_3_gram695_left.bind (run row17503Orientation.signs 40 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a081408187318031) = box17503_3_gram696_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a081408187318031 box17503_3_gram696_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a8 box17503_3_gram696_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a2 box17503_3_gram696_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8 box17503_3_gram696_run24_eq (box17503_3_gram696_run32_eq))))

def box17503_3_gram696 : Tree 11 := .close 40 0x8094905292a1a9814081a8719571a25190418731803184a021a0a25075a850a8a1875187a087918471837083817350a287a175a1a251873184a075a871a851a887a3518384a1a381a081408187318031
private theorem box17503_3_gram696_checked : box17503_3_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram695_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram696_run (by decide +kernel)

private def box17503_3_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram695_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183a08175a853a887a3a08384a1a3818031))).map Grid.toRows)
private def box17503_3_gram697_run0 : Option (Grid 11) := box17503_3_gram697_run0Rows.map Grid.ofRows
private theorem box17503_3_gram697_run0_eq : (box17503_3_gram695_right.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183a08175a853a887a3a08384a1a3818031)) = box17503_3_gram697_run0 := by decide +kernel

private def box17503_3_gram697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram697_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183))).map Grid.toRows)
private def box17503_3_gram697_run8 : Option (Grid 11) := box17503_3_gram697_run8Rows.map Grid.ofRows
private theorem box17503_3_gram697_run8_eq : (box17503_3_gram697_run0.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183)) = box17503_3_gram697_run8 := by decide +kernel

private def box17503_3_gram697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram697_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a08791847183))).map Grid.toRows)
private def box17503_3_gram697_run16 : Option (Grid 11) := box17503_3_gram697_run16Rows.map Grid.ofRows
private theorem box17503_3_gram697_run16_eq : (box17503_3_gram697_run8.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a08791847183)) = box17503_3_gram697_run16 := by decide +kernel

private def box17503_3_gram697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram697_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781))).map Grid.toRows)
private def box17503_3_gram697_run24 : Option (Grid 11) := box17503_3_gram697_run24Rows.map Grid.ofRows
private theorem box17503_3_gram697_run24_eq : (box17503_3_gram697_run16.bind (run row17503Orientation.signs 8 0xa52121305120a210321021a99276a28572859184a97475a174a19781)) = box17503_3_gram697_run24 := by decide +kernel

private def box17503_3_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram697_run24.bind (run row17503Orientation.signs 6 0xa52121305120a210321021a9))).map Grid.toRows)
private def box17503_3_gram697_run32 : Option (Grid 11) := box17503_3_gram697_run32Rows.map Grid.ofRows
private theorem box17503_3_gram697_run32_eq : (box17503_3_gram697_run24.bind (run row17503Orientation.signs 6 0xa52121305120a210321021a9)) = box17503_3_gram697_run32 := by decide +kernel

private theorem box17503_3_gram697_run : box17503_3_gram695_right.bind (run row17503Orientation.signs 38 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183a08175a853a887a3a08384a1a3818031) = box17503_3_gram697_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183a08175a853a887a3a08384a1a3818031 box17503_3_gram697_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183 box17503_3_gram697_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a08791847183 box17503_3_gram697_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa52121305120a210321021a99276a28572859184a97475a174a19781 box17503_3_gram697_run24_eq (box17503_3_gram697_run32_eq))))

def box17503_3_gram697 : Tree 11 := .close 38 0xa52121305120a210321021a99276a28572859184a97475a174a19781748184a082a050a85187a0879184718387a1408187a575a1a25184a051a85183a08175a853a887a3a08384a1a3818031
private theorem box17503_3_gram697_checked : box17503_3_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram695_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram697_run (by decide +kernel)

def box17503_3_gram695 : Tree 11 := .split 3 0x53a884a1a381 1 8 (121256414159129) box17503_3_gram696 box17503_3_gram697
private theorem box17503_3_gram695_checked : box17503_3_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram694_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram695_run box17503_3_gram695_left_eq box17503_3_gram695_right_eq box17503_3_gram696_checked box17503_3_gram697_checked

private def box17503_3_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram694_right.bind (run row17503Orientation.signs 5 0x40a153a8a08384a1a381))).map Grid.toRows)
private def box17503_3_gram698_run0 : Option (Grid 11) := box17503_3_gram698_run0Rows.map Grid.ofRows
private theorem box17503_3_gram698_run0_eq : (box17503_3_gram694_right.bind (run row17503Orientation.signs 5 0x40a153a8a08384a1a381)) = box17503_3_gram698_run0 := by decide +kernel

private theorem box17503_3_gram698_run : box17503_3_gram694_right.bind (run row17503Orientation.signs 5 0x40a153a8a08384a1a381) = box17503_3_gram698_run0 :=
  box17503_3_gram698_run0_eq

private def box17503_3_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram698_run0 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram698_left : Option (Grid 11) := box17503_3_gram698_leftRows.map Grid.ofRows
private theorem box17503_3_gram698_left_eq : splitChild? row17503Orientation.signs box17503_3_gram698_run0 0 0 1 8 (121256414159129) false = box17503_3_gram698_left := by decide +kernel

private def box17503_3_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram698_run0 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram698_right : Option (Grid 11) := box17503_3_gram698_rightRows.map Grid.ofRows
private theorem box17503_3_gram698_right_eq : splitChild? row17503Orientation.signs box17503_3_gram698_run0 0 0 1 8 (121256414159129) true = box17503_3_gram698_right := by decide +kernel

private def box17503_3_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram698_left.bind (run row17503Orientation.signs 3 0xa87387a18731))).map Grid.toRows)
private def box17503_3_gram699_run0 : Option (Grid 11) := box17503_3_gram699_run0Rows.map Grid.ofRows
private theorem box17503_3_gram699_run0_eq : (box17503_3_gram698_left.bind (run row17503Orientation.signs 3 0xa87387a18731)) = box17503_3_gram699_run0 := by decide +kernel

private theorem box17503_3_gram699_run : box17503_3_gram698_left.bind (run row17503Orientation.signs 3 0xa87387a18731) = box17503_3_gram699_run0 :=
  box17503_3_gram699_run0_eq

def box17503_3_gram699 : Tree 11 := .close 3 0xa87387a18731
private theorem box17503_3_gram699_checked : box17503_3_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram698_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram699_run (by decide +kernel)

private def box17503_3_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram698_right.bind (run row17503Orientation.signs 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a851a887a3518384a1a381a08140818031))).map Grid.toRows)
private def box17503_3_gram700_run0 : Option (Grid 11) := box17503_3_gram700_run0Rows.map Grid.ofRows
private theorem box17503_3_gram700_run0_eq : (box17503_3_gram698_right.bind (run row17503Orientation.signs 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a851a887a3518384a1a381a08140818031)) = box17503_3_gram700_run0 := by decide +kernel

private def box17503_3_gram700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram700_run0.bind (run row17503Orientation.signs 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a8))).map Grid.toRows)
private def box17503_3_gram700_run8 : Option (Grid 11) := box17503_3_gram700_run8Rows.map Grid.ofRows
private theorem box17503_3_gram700_run8_eq : (box17503_3_gram700_run0.bind (run row17503Orientation.signs 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a8)) = box17503_3_gram700_run8 := by decide +kernel

private def box17503_3_gram700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram700_run8.bind (run row17503Orientation.signs 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a087))).map Grid.toRows)
private def box17503_3_gram700_run16 : Option (Grid 11) := box17503_3_gram700_run16Rows.map Grid.ofRows
private theorem box17503_3_gram700_run16_eq : (box17503_3_gram700_run8.bind (run row17503Orientation.signs 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a087)) = box17503_3_gram700_run16 := by decide +kernel

private def box17503_3_gram700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram700_run16.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381))).map Grid.toRows)
private def box17503_3_gram700_run24 : Option (Grid 11) := box17503_3_gram700_run24Rows.map Grid.ofRows
private theorem box17503_3_gram700_run24_eq : (box17503_3_gram700_run16.bind (run row17503Orientation.signs 8 0x729692857285954375a154a197819381)) = box17503_3_gram700_run24 := by decide +kernel

private theorem box17503_3_gram700_run : box17503_3_gram698_right.bind (run row17503Orientation.signs 32 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a851a887a3518384a1a381a08140818031) = box17503_3_gram700_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a851a887a3518384a1a381a08140818031 box17503_3_gram700_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a8 box17503_3_gram700_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x729692857285954375a154a19781938143815371873184a082a075a85187a087 box17503_3_gram700_run16_eq (box17503_3_gram700_run24_eq)))

def box17503_3_gram700 : Tree 11 := .close 32 0x729692857285954375a154a19781938143815371873184a082a075a85187a0879184718387a175a14081a25184a075a851a887a3518384a1a381a08140818031
private theorem box17503_3_gram700_checked : box17503_3_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram698_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram700_run (by decide +kernel)

def box17503_3_gram698 : Tree 11 := .split 5 0x40a153a8a08384a1a381 1 8 (121256414159129) box17503_3_gram699 box17503_3_gram700
private theorem box17503_3_gram698_checked : box17503_3_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram694_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram698_run box17503_3_gram698_left_eq box17503_3_gram698_right_eq box17503_3_gram699_checked box17503_3_gram700_checked

def box17503_3_gram694 : Tree 11 := .split 1 0xa371 8 10 (-67299320061416) box17503_3_gram695 box17503_3_gram698
private theorem box17503_3_gram694_checked : box17503_3_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram693_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram694_run box17503_3_gram694_left_eq box17503_3_gram694_right_eq box17503_3_gram695_checked box17503_3_gram698_checked

private def box17503_3_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram693_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_3_gram701_run0 : Option (Grid 11) := box17503_3_gram701_run0Rows.map Grid.ofRows
private theorem box17503_3_gram701_run0_eq : (box17503_3_gram693_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_3_gram701_run0 := by decide +kernel

private theorem box17503_3_gram701_run : box17503_3_gram693_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_3_gram701_run0 :=
  box17503_3_gram701_run0_eq

private def box17503_3_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram701_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
private def box17503_3_gram701_left : Option (Grid 11) := box17503_3_gram701_leftRows.map Grid.ofRows
private theorem box17503_3_gram701_left_eq : splitChild? row17503Orientation.signs box17503_3_gram701_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram701_left := by decide +kernel

private def box17503_3_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram701_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
private def box17503_3_gram701_right : Option (Grid 11) := box17503_3_gram701_rightRows.map Grid.ofRows
private theorem box17503_3_gram701_right_eq : splitChild? row17503Orientation.signs box17503_3_gram701_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram701_right := by decide +kernel

private theorem box17503_3_gram702_run : box17503_3_gram701_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram701_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram701_left

private def box17503_3_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram701_left 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram702_left : Option (Grid 11) := box17503_3_gram702_leftRows.map Grid.ofRows
private theorem box17503_3_gram702_left_eq : splitChild? row17503Orientation.signs box17503_3_gram701_left 0 0 1 8 (121256414159129) false = box17503_3_gram702_left := by decide +kernel

private def box17503_3_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram701_left 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram702_right : Option (Grid 11) := box17503_3_gram702_rightRows.map Grid.ofRows
private theorem box17503_3_gram702_right_eq : splitChild? row17503Orientation.signs box17503_3_gram701_left 0 0 1 8 (121256414159129) true = box17503_3_gram702_right := by decide +kernel

private def box17503_3_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram702_left.bind (run row17503Orientation.signs 6 0x408184a040a1a08187318031))).map Grid.toRows)
private def box17503_3_gram703_run0 : Option (Grid 11) := box17503_3_gram703_run0Rows.map Grid.ofRows
private theorem box17503_3_gram703_run0_eq : (box17503_3_gram702_left.bind (run row17503Orientation.signs 6 0x408184a040a1a08187318031)) = box17503_3_gram703_run0 := by decide +kernel

private theorem box17503_3_gram703_run : box17503_3_gram702_left.bind (run row17503Orientation.signs 6 0x408184a040a1a08187318031) = box17503_3_gram703_run0 :=
  box17503_3_gram703_run0_eq

private def box17503_3_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram703_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram703_left : Option (Grid 11) := box17503_3_gram703_leftRows.map Grid.ofRows
private theorem box17503_3_gram703_left_eq : splitChild? row17503Orientation.signs box17503_3_gram703_run0 0 0 1 10 (131618257127873) false = box17503_3_gram703_left := by decide +kernel

private def box17503_3_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram703_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram703_right : Option (Grid 11) := box17503_3_gram703_rightRows.map Grid.ofRows
private theorem box17503_3_gram703_right_eq : splitChild? row17503Orientation.signs box17503_3_gram703_run0 0 0 1 10 (131618257127873) true = box17503_3_gram703_right := by decide +kernel

private def box17503_3_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram703_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a175a1a25184a075a851a887a3a381a081))).map Grid.toRows)
private def box17503_3_gram704_run0 : Option (Grid 11) := box17503_3_gram704_run0Rows.map Grid.ofRows
private theorem box17503_3_gram704_run0_eq : (box17503_3_gram703_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a175a1a25184a075a851a887a3a381a081)) = box17503_3_gram704_run0 := by decide +kernel

private def box17503_3_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram704_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a1))).map Grid.toRows)
private def box17503_3_gram704_run8 : Option (Grid 11) := box17503_3_gram704_run8Rows.map Grid.ofRows
private theorem box17503_3_gram704_run8_eq : (box17503_3_gram704_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a1)) = box17503_3_gram704_run8 := by decide +kernel

private def box17503_3_gram704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram704_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a981))).map Grid.toRows)
private def box17503_3_gram704_run16 : Option (Grid 11) := box17503_3_gram704_run16Rows.map Grid.ofRows
private theorem box17503_3_gram704_run16_eq : (box17503_3_gram704_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a981)) = box17503_3_gram704_run16 := by decide +kernel

private def box17503_3_gram704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram704_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_3_gram704_run24 : Option (Grid 11) := box17503_3_gram704_run24Rows.map Grid.ofRows
private theorem box17503_3_gram704_run24_eq : (box17503_3_gram704_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_3_gram704_run24 := by decide +kernel

private theorem box17503_3_gram704_run : box17503_3_gram703_left.bind (run row17503Orientation.signs 25 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a175a1a25184a075a851a887a3a381a081) = box17503_3_gram704_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a175a1a25184a075a851a887a3a381a081 box17503_3_gram704_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a1 box17503_3_gram704_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a7219772969276a285728575a192a1a981 box17503_3_gram704_run16_eq (box17503_3_gram704_run24_eq)))

def box17503_3_gram704 : Tree 11 := .close 25 0x21a7219772969276a285728575a192a1a9819781a25182a05187a0879184718387a175a1a25184a075a851a887a3a381a081
private theorem box17503_3_gram704_checked : box17503_3_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram703_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram704_run (by decide +kernel)

private def box17503_3_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram703_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_3_gram705_run0 : Option (Grid 11) := box17503_3_gram705_run0Rows.map Grid.ofRows
private theorem box17503_3_gram705_run0_eq : (box17503_3_gram703_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram705_run0 := by decide +kernel

private theorem box17503_3_gram705_run : box17503_3_gram703_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram705_run0 :=
  box17503_3_gram705_run0_eq

private def box17503_3_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram705_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram705_left : Option (Grid 11) := box17503_3_gram705_leftRows.map Grid.ofRows
private theorem box17503_3_gram705_left_eq : splitChild? row17503Orientation.signs box17503_3_gram705_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram705_left := by decide +kernel

private def box17503_3_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram705_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram705_right : Option (Grid 11) := box17503_3_gram705_rightRows.map Grid.ofRows
private theorem box17503_3_gram705_right_eq : splitChild? row17503Orientation.signs box17503_3_gram705_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram705_right := by decide +kernel

private def box17503_3_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram705_left.bind (run row17503Orientation.signs 8 0x92769285728595439781938182a087a175a154a14381a251215075a853a851a850a882a5918487a3a38184a0))).map Grid.toRows)
private def box17503_3_gram706_run0 : Option (Grid 11) := box17503_3_gram706_run0Rows.map Grid.ofRows
private theorem box17503_3_gram706_run0_eq : (box17503_3_gram705_left.bind (run row17503Orientation.signs 8 0x92769285728595439781938182a087a175a154a14381a251215075a853a851a850a882a5918487a3a38184a0)) = box17503_3_gram706_run0 := by decide +kernel

private def box17503_3_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram706_run0.bind (run row17503Orientation.signs 8 0x92769285728595439781938182a087a175a154a14381a251215075a8))).map Grid.toRows)
private def box17503_3_gram706_run8 : Option (Grid 11) := box17503_3_gram706_run8Rows.map Grid.ofRows
private theorem box17503_3_gram706_run8_eq : (box17503_3_gram706_run0.bind (run row17503Orientation.signs 8 0x92769285728595439781938182a087a175a154a14381a251215075a8)) = box17503_3_gram706_run8 := by decide +kernel

private def box17503_3_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram706_run8.bind (run row17503Orientation.signs 6 0x927692857285954397819381))).map Grid.toRows)
private def box17503_3_gram706_run16 : Option (Grid 11) := box17503_3_gram706_run16Rows.map Grid.ofRows
private theorem box17503_3_gram706_run16_eq : (box17503_3_gram706_run8.bind (run row17503Orientation.signs 6 0x927692857285954397819381)) = box17503_3_gram706_run16 := by decide +kernel

private theorem box17503_3_gram706_run : box17503_3_gram705_left.bind (run row17503Orientation.signs 22 0x92769285728595439781938182a087a175a154a14381a251215075a853a851a850a882a5918487a3a38184a0) = box17503_3_gram706_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92769285728595439781938182a087a175a154a14381a251215075a853a851a850a882a5918487a3a38184a0 box17503_3_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92769285728595439781938182a087a175a154a14381a251215075a8 box17503_3_gram706_run8_eq (box17503_3_gram706_run16_eq))

def box17503_3_gram706 : Tree 11 := .close 22 0x92769285728595439781938182a087a175a154a14381a251215075a853a851a850a882a5918487a3a38184a0
private theorem box17503_3_gram706_checked : box17503_3_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram705_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram706_run (by decide +kernel)

private def box17503_3_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram705_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a851a850a8918487a3a381a081408184a0))).map Grid.toRows)
private def box17503_3_gram707_run0 : Option (Grid 11) := box17503_3_gram707_run0Rows.map Grid.ofRows
private theorem box17503_3_gram707_run0_eq : (box17503_3_gram705_right.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a851a850a8918487a3a381a081408184a0)) = box17503_3_gram707_run0 := by decide +kernel

private def box17503_3_gram707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram707_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a8))).map Grid.toRows)
private def box17503_3_gram707_run8 : Option (Grid 11) := box17503_3_gram707_run8Rows.map Grid.ofRows
private theorem box17503_3_gram707_run8_eq : (box17503_3_gram707_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a8)) = box17503_3_gram707_run8 := by decide +kernel

private def box17503_3_gram707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram707_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a28572859184))).map Grid.toRows)
private def box17503_3_gram707_run16 : Option (Grid 11) := box17503_3_gram707_run16Rows.map Grid.ofRows
private theorem box17503_3_gram707_run16_eq : (box17503_3_gram707_run8.bind (run row17503Orientation.signs 6 0xa21021a99276a28572859184)) = box17503_3_gram707_run16 := by decide +kernel

private theorem box17503_3_gram707_run : box17503_3_gram705_right.bind (run row17503Orientation.signs 22 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a851a850a8918487a3a381a081408184a0) = box17503_3_gram707_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a851a850a8918487a3a381a081408184a0 box17503_3_gram707_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a8 box17503_3_gram707_run8_eq (box17503_3_gram707_run16_eq))

def box17503_3_gram707 : Tree 11 := .close 22 0xa21021a99276a2857285918487a175a1a981978184a082a0a25075a851a850a8918487a3a381a081408184a0
private theorem box17503_3_gram707_checked : box17503_3_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram705_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram707_run (by decide +kernel)

def box17503_3_gram705 : Tree 11 := .split 1 0xa041 8 10 (-80163107474708) box17503_3_gram706 box17503_3_gram707
private theorem box17503_3_gram705_checked : box17503_3_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram703_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram705_run box17503_3_gram705_left_eq box17503_3_gram705_right_eq box17503_3_gram706_checked box17503_3_gram707_checked

def box17503_3_gram703 : Tree 11 := .split 6 0x408184a040a1a08187318031 1 10 (131618257127873) box17503_3_gram704 box17503_3_gram705
private theorem box17503_3_gram703_checked : box17503_3_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram702_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram703_run box17503_3_gram703_left_eq box17503_3_gram703_right_eq box17503_3_gram704_checked box17503_3_gram705_checked

private def box17503_3_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram702_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_3_gram708_run0 : Option (Grid 11) := box17503_3_gram708_run0Rows.map Grid.ofRows
private theorem box17503_3_gram708_run0_eq : (box17503_3_gram702_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_3_gram708_run0 := by decide +kernel

private theorem box17503_3_gram708_run : box17503_3_gram702_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_3_gram708_run0 :=
  box17503_3_gram708_run0_eq

private def box17503_3_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram708_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram708_left : Option (Grid 11) := box17503_3_gram708_leftRows.map Grid.ofRows
private theorem box17503_3_gram708_left_eq : splitChild? row17503Orientation.signs box17503_3_gram708_run0 0 0 1 10 (131618257127873) false = box17503_3_gram708_left := by decide +kernel

private def box17503_3_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram708_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram708_right : Option (Grid 11) := box17503_3_gram708_rightRows.map Grid.ofRows
private theorem box17503_3_gram708_right_eq : splitChild? row17503Orientation.signs box17503_3_gram708_run0 0 0 1 10 (131618257127873) true = box17503_3_gram708_right := by decide +kernel

private def box17503_3_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram708_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25175a851a887a384a1a381a081a371))).map Grid.toRows)
private def box17503_3_gram709_run0 : Option (Grid 11) := box17503_3_gram709_run0Rows.map Grid.ofRows
private theorem box17503_3_gram709_run0_eq : (box17503_3_gram708_left.bind (run row17503Orientation.signs 8 0x87a187a575a1a25175a851a887a384a1a381a081a371)) = box17503_3_gram709_run0 := by decide +kernel

private def box17503_3_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram709_run0.bind (run row17503Orientation.signs 3 0x87a187a575a1))).map Grid.toRows)
private def box17503_3_gram709_run8 : Option (Grid 11) := box17503_3_gram709_run8Rows.map Grid.ofRows
private theorem box17503_3_gram709_run8_eq : (box17503_3_gram709_run0.bind (run row17503Orientation.signs 3 0x87a187a575a1)) = box17503_3_gram709_run8 := by decide +kernel

private theorem box17503_3_gram709_run : box17503_3_gram708_left.bind (run row17503Orientation.signs 11 0x87a187a575a1a25175a851a887a384a1a381a081a371) = box17503_3_gram709_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x87a187a575a1a25175a851a887a384a1a381a081a371 box17503_3_gram709_run0_eq (box17503_3_gram709_run8_eq)

private def box17503_3_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram709_run8 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram709_left : Option (Grid 11) := box17503_3_gram709_leftRows.map Grid.ofRows
private theorem box17503_3_gram709_left_eq : splitChild? row17503Orientation.signs box17503_3_gram709_run8 0 0 8 10 (-80163107474708) false = box17503_3_gram709_left := by decide +kernel

private def box17503_3_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram709_run8 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram709_right : Option (Grid 11) := box17503_3_gram709_rightRows.map Grid.ofRows
private theorem box17503_3_gram709_right_eq : splitChild? row17503Orientation.signs box17503_3_gram709_run8 0 0 8 10 (-80163107474708) true = box17503_3_gram709_right := by decide +kernel

private def box17503_3_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram709_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592857285954397819381438182a0a285918454a184a082a053a851a882a54081))).map Grid.toRows)
private def box17503_3_gram710_run0 : Option (Grid 11) := box17503_3_gram710_run0Rows.map Grid.ofRows
private theorem box17503_3_gram710_run0_eq : (box17503_3_gram709_left.bind (run row17503Orientation.signs 8 0x21a772969276a28592857285954397819381438182a0a285918454a184a082a053a851a882a54081)) = box17503_3_gram710_run0 := by decide +kernel

private def box17503_3_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram710_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592857285954397819381438182a0a285))).map Grid.toRows)
private def box17503_3_gram710_run8 : Option (Grid 11) := box17503_3_gram710_run8Rows.map Grid.ofRows
private theorem box17503_3_gram710_run8_eq : (box17503_3_gram710_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28592857285954397819381438182a0a285)) = box17503_3_gram710_run8 := by decide +kernel

private def box17503_3_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram710_run8.bind (run row17503Orientation.signs 4 0x21a772969276a285))).map Grid.toRows)
private def box17503_3_gram710_run16 : Option (Grid 11) := box17503_3_gram710_run16Rows.map Grid.ofRows
private theorem box17503_3_gram710_run16_eq : (box17503_3_gram710_run8.bind (run row17503Orientation.signs 4 0x21a772969276a285)) = box17503_3_gram710_run16 := by decide +kernel

private theorem box17503_3_gram710_run : box17503_3_gram709_left.bind (run row17503Orientation.signs 20 0x21a772969276a28592857285954397819381438182a0a285918454a184a082a053a851a882a54081) = box17503_3_gram710_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x21a772969276a28592857285954397819381438182a0a285918454a184a082a053a851a882a54081 box17503_3_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x21a772969276a28592857285954397819381438182a0a285 box17503_3_gram710_run8_eq (box17503_3_gram710_run16_eq))

def box17503_3_gram710 : Tree 11 := .close 20 0x21a772969276a28592857285954397819381438182a0a285918454a184a082a053a851a882a54081
private theorem box17503_3_gram710_checked : box17503_3_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram709_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram710_run (by decide +kernel)

private def box17503_3_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram709_right.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a851a8a285918487a184a140a1a08182a0))).map Grid.toRows)
private def box17503_3_gram711_run0 : Option (Grid 11) := box17503_3_gram711_run0Rows.map Grid.ofRows
private theorem box17503_3_gram711_run0_eq : (box17503_3_gram709_right.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a851a8a285918487a184a140a1a08182a0)) = box17503_3_gram711_run0 := by decide +kernel

private def box17503_3_gram711_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram711_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a8))).map Grid.toRows)
private def box17503_3_gram711_run8 : Option (Grid 11) := box17503_3_gram711_run8Rows.map Grid.ofRows
private theorem box17503_3_gram711_run8_eq : (box17503_3_gram711_run0.bind (run row17503Orientation.signs 8 0x927692857285954375a154a197819381438184a082a053a8)) = box17503_3_gram711_run8 := by decide +kernel

private def box17503_3_gram711_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram711_run8.bind (run row17503Orientation.signs 4 0x9276928572859543))).map Grid.toRows)
private def box17503_3_gram711_run16 : Option (Grid 11) := box17503_3_gram711_run16Rows.map Grid.ofRows
private theorem box17503_3_gram711_run16_eq : (box17503_3_gram711_run8.bind (run row17503Orientation.signs 4 0x9276928572859543)) = box17503_3_gram711_run16 := by decide +kernel

private theorem box17503_3_gram711_run : box17503_3_gram709_right.bind (run row17503Orientation.signs 20 0x927692857285954375a154a197819381438184a082a053a851a8a285918487a184a140a1a08182a0) = box17503_3_gram711_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x927692857285954375a154a197819381438184a082a053a851a8a285918487a184a140a1a08182a0 box17503_3_gram711_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x927692857285954375a154a197819381438184a082a053a8 box17503_3_gram711_run8_eq (box17503_3_gram711_run16_eq))

def box17503_3_gram711 : Tree 11 := .close 20 0x927692857285954375a154a197819381438184a082a053a851a8a285918487a184a140a1a08182a0
private theorem box17503_3_gram711_checked : box17503_3_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram709_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram711_run (by decide +kernel)

def box17503_3_gram709 : Tree 11 := .split 11 0x87a187a575a1a25175a851a887a384a1a381a081a371 8 10 (-80163107474708) box17503_3_gram710 box17503_3_gram711
private theorem box17503_3_gram709_checked : box17503_3_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram708_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram709_run box17503_3_gram709_left_eq box17503_3_gram709_right_eq box17503_3_gram710_checked box17503_3_gram711_checked

private def box17503_3_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram708_right.bind (run row17503Orientation.signs 5 0x9031938191a4a371a041))).map Grid.toRows)
private def box17503_3_gram712_run0 : Option (Grid 11) := box17503_3_gram712_run0Rows.map Grid.ofRows
private theorem box17503_3_gram712_run0_eq : (box17503_3_gram708_right.bind (run row17503Orientation.signs 5 0x9031938191a4a371a041)) = box17503_3_gram712_run0 := by decide +kernel

private theorem box17503_3_gram712_run : box17503_3_gram708_right.bind (run row17503Orientation.signs 5 0x9031938191a4a371a041) = box17503_3_gram712_run0 :=
  box17503_3_gram712_run0_eq

private def box17503_3_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram712_run0 0 0 8 10 (-80163107474708) false).map Grid.toRows)
private def box17503_3_gram712_left : Option (Grid 11) := box17503_3_gram712_leftRows.map Grid.ofRows
private theorem box17503_3_gram712_left_eq : splitChild? row17503Orientation.signs box17503_3_gram712_run0 0 0 8 10 (-80163107474708) false = box17503_3_gram712_left := by decide +kernel

private def box17503_3_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram712_run0 0 0 8 10 (-80163107474708) true).map Grid.toRows)
private def box17503_3_gram712_right : Option (Grid 11) := box17503_3_gram712_rightRows.map Grid.ofRows
private theorem box17503_3_gram712_right_eq : splitChild? row17503Orientation.signs box17503_3_gram712_run0 0 0 8 10 (-80163107474708) true = box17503_3_gram712_right := by decide +kernel

private def box17503_3_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram712_left.bind (run row17503Orientation.signs 8 0x905221a0a285928582a0a28582a082a5954354a14381a25153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_3_gram713_run0 : Option (Grid 11) := box17503_3_gram713_run0Rows.map Grid.ofRows
private theorem box17503_3_gram713_run0_eq : (box17503_3_gram712_left.bind (run row17503Orientation.signs 8 0x905221a0a285928582a0a28582a082a5954354a14381a25153a851a850a884a1a381a081)) = box17503_3_gram713_run0 := by decide +kernel

private def box17503_3_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram713_run0.bind (run row17503Orientation.signs 8 0x905221a0a285928582a0a28582a082a5954354a1))).map Grid.toRows)
private def box17503_3_gram713_run8 : Option (Grid 11) := box17503_3_gram713_run8Rows.map Grid.ofRows
private theorem box17503_3_gram713_run8_eq : (box17503_3_gram713_run0.bind (run row17503Orientation.signs 8 0x905221a0a285928582a0a28582a082a5954354a1)) = box17503_3_gram713_run8 := by decide +kernel

private def box17503_3_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram713_run8.bind (run row17503Orientation.signs 2 0x905221a0))).map Grid.toRows)
private def box17503_3_gram713_run16 : Option (Grid 11) := box17503_3_gram713_run16Rows.map Grid.ofRows
private theorem box17503_3_gram713_run16_eq : (box17503_3_gram713_run8.bind (run row17503Orientation.signs 2 0x905221a0)) = box17503_3_gram713_run16 := by decide +kernel

private theorem box17503_3_gram713_run : box17503_3_gram712_left.bind (run row17503Orientation.signs 18 0x905221a0a285928582a0a28582a082a5954354a14381a25153a851a850a884a1a381a081) = box17503_3_gram713_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x905221a0a285928582a0a28582a082a5954354a14381a25153a851a850a884a1a381a081 box17503_3_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x905221a0a285928582a0a28582a082a5954354a1 box17503_3_gram713_run8_eq (box17503_3_gram713_run16_eq))

private def box17503_3_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram713_run16 0 0 1 8 (133703210831663) false).map Grid.toRows)
private def box17503_3_gram713_left : Option (Grid 11) := box17503_3_gram713_leftRows.map Grid.ofRows
private theorem box17503_3_gram713_left_eq : splitChild? row17503Orientation.signs box17503_3_gram713_run16 0 0 1 8 (133703210831663) false = box17503_3_gram713_left := by decide +kernel

private def box17503_3_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram713_run16 0 0 1 8 (133703210831663) true).map Grid.toRows)
private def box17503_3_gram713_right : Option (Grid 11) := box17503_3_gram713_rightRows.map Grid.ofRows
private theorem box17503_3_gram713_right_eq : splitChild? row17503Orientation.signs box17503_3_gram713_run16 0 0 1 8 (133703210831663) true = box17503_3_gram713_right := by decide +kernel

private def box17503_3_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram713_left.bind (run row17503Orientation.signs 8 0x905292a1a981908121a0a92091849084954384a14381a08140818031))).map Grid.toRows)
private def box17503_3_gram714_run0 : Option (Grid 11) := box17503_3_gram714_run0Rows.map Grid.ofRows
private theorem box17503_3_gram714_run0_eq : (box17503_3_gram713_left.bind (run row17503Orientation.signs 8 0x905292a1a981908121a0a92091849084954384a14381a08140818031)) = box17503_3_gram714_run0 := by decide +kernel

private def box17503_3_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram714_run0.bind (run row17503Orientation.signs 6 0x905292a1a981908121a0a920))).map Grid.toRows)
private def box17503_3_gram714_run8 : Option (Grid 11) := box17503_3_gram714_run8Rows.map Grid.ofRows
private theorem box17503_3_gram714_run8_eq : (box17503_3_gram714_run0.bind (run row17503Orientation.signs 6 0x905292a1a981908121a0a920)) = box17503_3_gram714_run8 := by decide +kernel

private theorem box17503_3_gram714_run : box17503_3_gram713_left.bind (run row17503Orientation.signs 14 0x905292a1a981908121a0a92091849084954384a14381a08140818031) = box17503_3_gram714_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905292a1a981908121a0a92091849084954384a14381a08140818031 box17503_3_gram714_run0_eq (box17503_3_gram714_run8_eq)

def box17503_3_gram714 : Tree 11 := .close 14 0x905292a1a981908121a0a92091849084954384a14381a08140818031
private theorem box17503_3_gram714_checked : box17503_3_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram713_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram714_run (by decide +kernel)

private def box17503_3_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram713_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a2905284a192a140a1a98193814381a0818031))).map Grid.toRows)
private def box17503_3_gram715_run0 : Option (Grid 11) := box17503_3_gram715_run0Rows.map Grid.ofRows
private theorem box17503_3_gram715_run0_eq : (box17503_3_gram713_right.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a2905284a192a140a1a98193814381a0818031)) = box17503_3_gram715_run0 := by decide +kernel

private def box17503_3_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram715_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a29052))).map Grid.toRows)
private def box17503_3_gram715_run8 : Option (Grid 11) := box17503_3_gram715_run8Rows.map Grid.ofRows
private theorem box17503_3_gram715_run8_eq : (box17503_3_gram715_run0.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a29052)) = box17503_3_gram715_run8 := by decide +kernel

private def box17503_3_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram715_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92142a021a09180))).map Grid.toRows)
private def box17503_3_gram715_run16 : Option (Grid 11) := box17503_3_gram715_run16Rows.map Grid.ofRows
private theorem box17503_3_gram715_run16_eq : (box17503_3_gram715_run8.bind (run row17503Orientation.signs 8 0xa94292a142a1a291a941a92142a021a09180)) = box17503_3_gram715_run16 := by decide +kernel

private def box17503_3_gram715_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram715_run16.bind (run row17503Orientation.signs 1 0xa942))).map Grid.toRows)
private def box17503_3_gram715_run24 : Option (Grid 11) := box17503_3_gram715_run24Rows.map Grid.ofRows
private theorem box17503_3_gram715_run24_eq : (box17503_3_gram715_run16.bind (run row17503Orientation.signs 1 0xa942)) = box17503_3_gram715_run24 := by decide +kernel

private theorem box17503_3_gram715_run : box17503_3_gram713_right.bind (run row17503Orientation.signs 25 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a2905284a192a140a1a98193814381a0818031) = box17503_3_gram715_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a2905284a192a140a1a98193814381a0818031 box17503_3_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a29052 box17503_3_gram715_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa94292a142a1a291a941a92142a021a09180 box17503_3_gram715_run16_eq (box17503_3_gram715_run24_eq)))

def box17503_3_gram715 : Tree 11 := .close 25 0xa94292a142a1a291a941a92142a021a09180a9204298928591849084954391a2905284a192a140a1a98193814381a0818031
private theorem box17503_3_gram715_checked : box17503_3_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram713_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram715_run (by decide +kernel)

def box17503_3_gram713 : Tree 11 := .split 18 0x905221a0a285928582a0a28582a082a5954354a14381a25153a851a850a884a1a381a081 1 8 (133703210831663) box17503_3_gram714 box17503_3_gram715
private theorem box17503_3_gram713_checked : box17503_3_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram712_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram713_run box17503_3_gram713_left_eq box17503_3_gram713_right_eq box17503_3_gram714_checked box17503_3_gram715_checked

private def box17503_3_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram712_right.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a25175a853a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_3_gram716_run0 : Option (Grid 11) := box17503_3_gram716_run0Rows.map Grid.ofRows
private theorem box17503_3_gram716_run0_eq : (box17503_3_gram712_right.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a25175a853a851a8918487a384a1a381a081)) = box17503_3_gram716_run0 := by decide +kernel

private def box17503_3_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram716_run0.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a251))).map Grid.toRows)
private def box17503_3_gram716_run8 : Option (Grid 11) := box17503_3_gram716_run8Rows.map Grid.ofRows
private theorem box17503_3_gram716_run8_eq : (box17503_3_gram716_run0.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a251)) = box17503_3_gram716_run8 := by decide +kernel

private def box17503_3_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram716_run8.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a2859543))).map Grid.toRows)
private def box17503_3_gram716_run16 : Option (Grid 11) := box17503_3_gram716_run16Rows.map Grid.ofRows
private theorem box17503_3_gram716_run16_eq : (box17503_3_gram716_run8.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a2859543)) = box17503_3_gram716_run16 := by decide +kernel

private def box17503_3_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram716_run16.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a19781))).map Grid.toRows)
private def box17503_3_gram716_run24 : Option (Grid 11) := box17503_3_gram716_run24Rows.map Grid.ofRows
private theorem box17503_3_gram716_run24_eq : (box17503_3_gram716_run16.bind (run row17503Orientation.signs 8 0xa241429821a772969276a2859285829472a142a19781)) = box17503_3_gram716_run24 := by decide +kernel

private def box17503_3_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram716_run24.bind (run row17503Orientation.signs 3 0xa241429821a7))).map Grid.toRows)
private def box17503_3_gram716_run32 : Option (Grid 11) := box17503_3_gram716_run32Rows.map Grid.ofRows
private theorem box17503_3_gram716_run32_eq : (box17503_3_gram716_run24.bind (run row17503Orientation.signs 3 0xa241429821a7)) = box17503_3_gram716_run32 := by decide +kernel

private theorem box17503_3_gram716_run : box17503_3_gram712_right.bind (run row17503Orientation.signs 35 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a25175a853a851a8918487a384a1a381a081) = box17503_3_gram716_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a25175a853a851a8918487a384a1a381a081 box17503_3_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a251 box17503_3_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a2859543 box17503_3_gram716_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa241429821a772969276a2859285829472a142a19781 box17503_3_gram716_run24_eq (box17503_3_gram716_run32_eq))))

def box17503_3_gram716 : Tree 11 := .close 35 0xa241429821a772969276a2859285829472a142a1978121a04298a285928582a042a0a285954387a19381438182a087a575a154a1a25175a853a851a8918487a384a1a381a081
private theorem box17503_3_gram716_checked : box17503_3_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram712_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram716_run (by decide +kernel)

def box17503_3_gram712 : Tree 11 := .split 5 0x9031938191a4a371a041 8 10 (-80163107474708) box17503_3_gram713 box17503_3_gram716
private theorem box17503_3_gram712_checked : box17503_3_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram708_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram712_run box17503_3_gram712_left_eq box17503_3_gram712_right_eq box17503_3_gram713_checked box17503_3_gram716_checked

def box17503_3_gram708 : Tree 11 := .split 1 0x8031 1 10 (131618257127873) box17503_3_gram709 box17503_3_gram712
private theorem box17503_3_gram708_checked : box17503_3_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram702_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram708_run box17503_3_gram708_left_eq box17503_3_gram708_right_eq box17503_3_gram709_checked box17503_3_gram712_checked

def box17503_3_gram702 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram703 box17503_3_gram708
private theorem box17503_3_gram702_checked : box17503_3_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram701_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram702_run box17503_3_gram702_left_eq box17503_3_gram702_right_eq box17503_3_gram703_checked box17503_3_gram708_checked

private theorem box17503_3_gram717_run : box17503_3_gram701_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram701_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram701_right

private def box17503_3_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram701_right 0 0 1 8 (121256414159129) false).map Grid.toRows)
private def box17503_3_gram717_left : Option (Grid 11) := box17503_3_gram717_leftRows.map Grid.ofRows
private theorem box17503_3_gram717_left_eq : splitChild? row17503Orientation.signs box17503_3_gram701_right 0 0 1 8 (121256414159129) false = box17503_3_gram717_left := by decide +kernel

private def box17503_3_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram701_right 0 0 1 8 (121256414159129) true).map Grid.toRows)
private def box17503_3_gram717_right : Option (Grid 11) := box17503_3_gram717_rightRows.map Grid.ofRows
private theorem box17503_3_gram717_right_eq : splitChild? row17503Orientation.signs box17503_3_gram701_right 0 0 1 8 (121256414159129) true = box17503_3_gram717_right := by decide +kernel

private def box17503_3_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram717_left.bind (run row17503Orientation.signs 8 0x403143104381403184a043104381408184a05183408184a053a840a1a381a08187318031))).map Grid.toRows)
private def box17503_3_gram718_run0 : Option (Grid 11) := box17503_3_gram718_run0Rows.map Grid.ofRows
private theorem box17503_3_gram718_run0_eq : (box17503_3_gram717_left.bind (run row17503Orientation.signs 8 0x403143104381403184a043104381408184a05183408184a053a840a1a381a08187318031)) = box17503_3_gram718_run0 := by decide +kernel

private def box17503_3_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram718_run0.bind (run row17503Orientation.signs 8 0x403143104381403184a043104381408184a05183))).map Grid.toRows)
private def box17503_3_gram718_run8 : Option (Grid 11) := box17503_3_gram718_run8Rows.map Grid.ofRows
private theorem box17503_3_gram718_run8_eq : (box17503_3_gram718_run0.bind (run row17503Orientation.signs 8 0x403143104381403184a043104381408184a05183)) = box17503_3_gram718_run8 := by decide +kernel

private def box17503_3_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram718_run8.bind (run row17503Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box17503_3_gram718_run16 : Option (Grid 11) := box17503_3_gram718_run16Rows.map Grid.ofRows
private theorem box17503_3_gram718_run16_eq : (box17503_3_gram718_run8.bind (run row17503Orientation.signs 2 0x40314310)) = box17503_3_gram718_run16 := by decide +kernel

private theorem box17503_3_gram718_run : box17503_3_gram717_left.bind (run row17503Orientation.signs 18 0x403143104381403184a043104381408184a05183408184a053a840a1a381a08187318031) = box17503_3_gram718_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x403143104381403184a043104381408184a05183408184a053a840a1a381a08187318031 box17503_3_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x403143104381403184a043104381408184a05183 box17503_3_gram718_run8_eq (box17503_3_gram718_run16_eq))

private def box17503_3_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram718_run16 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram718_left : Option (Grid 11) := box17503_3_gram718_leftRows.map Grid.ofRows
private theorem box17503_3_gram718_left_eq : splitChild? row17503Orientation.signs box17503_3_gram718_run16 0 0 1 10 (131618257127873) false = box17503_3_gram718_left := by decide +kernel

private def box17503_3_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram718_run16 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram718_right : Option (Grid 11) := box17503_3_gram718_rightRows.map Grid.ofRows
private theorem box17503_3_gram718_right_eq : splitChild? row17503Orientation.signs box17503_3_gram718_run16 0 0 1 10 (131618257127873) true = box17503_3_gram718_right := by decide +kernel

private def box17503_3_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram718_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_3_gram719_run0 : Option (Grid 11) := box17503_3_gram719_run0Rows.map Grid.ofRows
private theorem box17503_3_gram719_run0_eq : (box17503_3_gram718_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_3_gram719_run0 := by decide +kernel

private theorem box17503_3_gram719_run : box17503_3_gram718_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_3_gram719_run0 :=
  box17503_3_gram719_run0_eq

def box17503_3_gram719 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_3_gram719_checked : box17503_3_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram718_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram719_run (by decide +kernel)

private def box17503_3_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram718_right.bind (run row17503Orientation.signs 8 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a870a850a8918487a3a381a341a0414310))).map Grid.toRows)
private def box17503_3_gram720_run0 : Option (Grid 11) := box17503_3_gram720_run0Rows.map Grid.ofRows
private theorem box17503_3_gram720_run0_eq : (box17503_3_gram718_right.bind (run row17503Orientation.signs 8 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a870a850a8918487a3a381a341a0414310)) = box17503_3_gram720_run0 := by decide +kernel

private def box17503_3_gram720_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram720_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a8))).map Grid.toRows)
private def box17503_3_gram720_run8 : Option (Grid 11) := box17503_3_gram720_run8Rows.map Grid.ofRows
private theorem box17503_3_gram720_run8_eq : (box17503_3_gram720_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a8)) = box17503_3_gram720_run8 := by decide +kernel

private def box17503_3_gram720_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram720_run8.bind (run row17503Orientation.signs 8 0x312021a99276a285728597a4918487a175a1))).map Grid.toRows)
private def box17503_3_gram720_run16 : Option (Grid 11) := box17503_3_gram720_run16Rows.map Grid.ofRows
private theorem box17503_3_gram720_run16_eq : (box17503_3_gram720_run8.bind (run row17503Orientation.signs 8 0x312021a99276a285728597a4918487a175a1)) = box17503_3_gram720_run16 := by decide +kernel

private def box17503_3_gram720_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram720_run16.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_3_gram720_run24 : Option (Grid 11) := box17503_3_gram720_run24Rows.map Grid.ofRows
private theorem box17503_3_gram720_run24_eq : (box17503_3_gram720_run16.bind (run row17503Orientation.signs 1 0x3120)) = box17503_3_gram720_run24 := by decide +kernel

private theorem box17503_3_gram720_run : box17503_3_gram718_right.bind (run row17503Orientation.signs 25 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a870a850a8918487a3a381a341a0414310) = box17503_3_gram720_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a870a850a8918487a3a381a341a0414310 box17503_3_gram720_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a8 box17503_3_gram720_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x312021a99276a285728597a4918487a175a1 box17503_3_gram720_run16_eq (box17503_3_gram720_run24_eq)))

def box17503_3_gram720 : Tree 11 := .close 25 0x312021a99276a285728597a4918487a175a174a1a98184a082a0a250743075a851a870a850a8918487a3a381a341a0414310
private theorem box17503_3_gram720_checked : box17503_3_gram720.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram718_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram720_run (by decide +kernel)

def box17503_3_gram718 : Tree 11 := .split 18 0x403143104381403184a043104381408184a05183408184a053a840a1a381a08187318031 1 10 (131618257127873) box17503_3_gram719 box17503_3_gram720
private theorem box17503_3_gram718_checked : box17503_3_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram717_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram718_run box17503_3_gram718_left_eq box17503_3_gram718_right_eq box17503_3_gram719_checked box17503_3_gram720_checked

private def box17503_3_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram717_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_3_gram721_run0 : Option (Grid 11) := box17503_3_gram721_run0Rows.map Grid.ofRows
private theorem box17503_3_gram721_run0_eq : (box17503_3_gram717_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_3_gram721_run0 := by decide +kernel

private theorem box17503_3_gram721_run : box17503_3_gram717_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_3_gram721_run0 :=
  box17503_3_gram721_run0_eq

private def box17503_3_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram721_run0 0 0 1 10 (131618257127873) false).map Grid.toRows)
private def box17503_3_gram721_left : Option (Grid 11) := box17503_3_gram721_leftRows.map Grid.ofRows
private theorem box17503_3_gram721_left_eq : splitChild? row17503Orientation.signs box17503_3_gram721_run0 0 0 1 10 (131618257127873) false = box17503_3_gram721_left := by decide +kernel

private def box17503_3_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram721_run0 0 0 1 10 (131618257127873) true).map Grid.toRows)
private def box17503_3_gram721_right : Option (Grid 11) := box17503_3_gram721_rightRows.map Grid.ofRows
private theorem box17503_3_gram721_right_eq : splitChild? row17503Orientation.signs box17503_3_gram721_run0 0 0 1 10 (131618257127873) true = box17503_3_gram721_right := by decide +kernel

private def box17503_3_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram721_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1a25184a075a851a887a340a1a381a081))).map Grid.toRows)
private def box17503_3_gram722_run0 : Option (Grid 11) := box17503_3_gram722_run0Rows.map Grid.ofRows
private theorem box17503_3_gram722_run0_eq : (box17503_3_gram721_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1a25184a075a851a887a340a1a381a081)) = box17503_3_gram722_run0 := by decide +kernel

private def box17503_3_gram722_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram722_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1))).map Grid.toRows)
private def box17503_3_gram722_run8 : Option (Grid 11) := box17503_3_gram722_run8Rows.map Grid.ofRows
private theorem box17503_3_gram722_run8_eq : (box17503_3_gram722_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1)) = box17503_3_gram722_run8 := by decide +kernel

private def box17503_3_gram722_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram722_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a97475a174a1))).map Grid.toRows)
private def box17503_3_gram722_run16 : Option (Grid 11) := box17503_3_gram722_run16Rows.map Grid.ofRows
private theorem box17503_3_gram722_run16_eq : (box17503_3_gram722_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a2857285a97475a174a1)) = box17503_3_gram722_run16 := by decide +kernel

private def box17503_3_gram722_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram722_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_3_gram722_run24 : Option (Grid 11) := box17503_3_gram722_run24Rows.map Grid.ofRows
private theorem box17503_3_gram722_run24_eq : (box17503_3_gram722_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_3_gram722_run24 := by decide +kernel

private theorem box17503_3_gram722_run : box17503_3_gram721_left.bind (run row17503Orientation.signs 25 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1a25184a075a851a887a340a1a381a081) = box17503_3_gram722_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1a25184a075a851a887a340a1a381a081 box17503_3_gram722_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1 box17503_3_gram722_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a2857285a97475a174a1 box17503_3_gram722_run16_eq (box17503_3_gram722_run24_eq)))

def box17503_3_gram722 : Tree 11 := .close 25 0x321032a921a99276a2857285a97475a174a1978174819381a37182a09184718387a1a25184a075a851a887a340a1a381a081
private theorem box17503_3_gram722_checked : box17503_3_gram722.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram721_left = true :=
  Tree.checkToFrom_close_eq box17503_3_gram722_run (by decide +kernel)

private def box17503_3_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram721_right.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a98182a09184a25184a051a851a440a1a041))).map Grid.toRows)
private def box17503_3_gram723_run0 : Option (Grid 11) := box17503_3_gram723_run0Rows.map Grid.ofRows
private theorem box17503_3_gram723_run0_eq : (box17503_3_gram721_right.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a98182a09184a25184a051a851a440a1a041)) = box17503_3_gram723_run0 := by decide +kernel

private def box17503_3_gram723_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram723_run0.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a981))).map Grid.toRows)
private def box17503_3_gram723_run8 : Option (Grid 11) := box17503_3_gram723_run8Rows.map Grid.ofRows
private theorem box17503_3_gram723_run8_eq : (box17503_3_gram723_run0.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a981)) = box17503_3_gram723_run8 := by decide +kernel

private def box17503_3_gram723_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram723_run8.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a982))).map Grid.toRows)
private def box17503_3_gram723_run16 : Option (Grid 11) := box17503_3_gram723_run16Rows.map Grid.ofRows
private theorem box17503_3_gram723_run16_eq : (box17503_3_gram723_run8.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a982)) = box17503_3_gram723_run16 := by decide +kernel

private def box17503_3_gram723_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram723_run16.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a1))).map Grid.toRows)
private def box17503_3_gram723_run24 : Option (Grid 11) := box17503_3_gram723_run24Rows.map Grid.ofRows
private theorem box17503_3_gram723_run24_eq : (box17503_3_gram723_run16.bind (run row17503Orientation.signs 8 0xa21021a991a8a28592a491a421a4a294829492a1)) = box17503_3_gram723_run24 := by decide +kernel

private def box17503_3_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram723_run24.bind (run row17503Orientation.signs 2 0xa21021a9))).map Grid.toRows)
private def box17503_3_gram723_run32 : Option (Grid 11) := box17503_3_gram723_run32Rows.map Grid.ofRows
private theorem box17503_3_gram723_run32_eq : (box17503_3_gram723_run24.bind (run row17503Orientation.signs 2 0xa21021a9)) = box17503_3_gram723_run32 := by decide +kernel

private theorem box17503_3_gram723_run : box17503_3_gram721_right.bind (run row17503Orientation.signs 34 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a98182a09184a25184a051a851a440a1a041) = box17503_3_gram723_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a98182a09184a25184a051a851a440a1a041 box17503_3_gram723_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a981 box17503_3_gram723_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a982 box17503_3_gram723_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa21021a991a8a28592a491a421a4a294829492a1 box17503_3_gram723_run24_eq (box17503_3_gram723_run32_eq))))

def box17503_3_gram723 : Tree 11 := .close 34 0xa21021a991a8a28592a491a421a4a294829492a142a1a981a92121a04298a28591a4a98292a182a042a021a0a28582a0a285a98182a09184a25184a051a851a440a1a041
private theorem box17503_3_gram723_checked : box17503_3_gram723.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram721_right = true :=
  Tree.checkToFrom_close_eq box17503_3_gram723_run (by decide +kernel)

def box17503_3_gram721 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (131618257127873) box17503_3_gram722 box17503_3_gram723
private theorem box17503_3_gram721_checked : box17503_3_gram721.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram717_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram721_run box17503_3_gram721_left_eq box17503_3_gram721_right_eq box17503_3_gram722_checked box17503_3_gram723_checked

def box17503_3_gram717 : Tree 11 := .split 0 0x0 1 8 (121256414159129) box17503_3_gram718 box17503_3_gram721
private theorem box17503_3_gram717_checked : box17503_3_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram701_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram717_run box17503_3_gram717_left_eq box17503_3_gram717_right_eq box17503_3_gram718_checked box17503_3_gram721_checked

def box17503_3_gram701 : Tree 11 := .split 2 0x51a4a041 8 10 (-67299320061416) box17503_3_gram702 box17503_3_gram717
private theorem box17503_3_gram701_checked : box17503_3_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram693_right = true :=
  Tree.checkToFrom_split_eq box17503_3_gram701_run box17503_3_gram701_left_eq box17503_3_gram701_right_eq box17503_3_gram702_checked box17503_3_gram717_checked

def box17503_3_gram693 : Tree 11 := .split 0 0x0 1 10 (118754469714581) box17503_3_gram694 box17503_3_gram701
theorem box17503_3_gram693_checked : box17503_3_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_3_gram692_left = true :=
  Tree.checkToFrom_split_eq box17503_3_gram693_run box17503_3_gram693_left_eq box17503_3_gram693_right_eq box17503_3_gram694_checked box17503_3_gram701_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
